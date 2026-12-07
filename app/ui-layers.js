// Layers tab UI: the world, the draw, the fits, the break-even card, the many-draws panel and the exact
// Frequency × severity card. Moved out of index.html (PLAN-ultimates R3). The page passes its helpers once
// through init and gets back { start, redraw } for its WORLDS table; the maths lives in layers.js.
'use strict';
(function (root) {
  function init(ctx) {
    const { E, $, pct, lean, download, floorBars, hoReset, holdoutPanel } = ctx;
  // ---------- claim-size layers (app/layers.js: world, exact moments, the fits from the data alone)
  const LY = window.Layers;
  const ls = { alpha: 2.5, cvF: 0.3, cvS: 0.3, disp: 1.5, J: 30, spread: 1, shock: 'none', cuts: [20, 100], seed: 1 };
  const L_SLIDERS = [
    { key: 'alpha', label: 'Tail index α <span class="sub">(smaller: heavier tail)</span>', min: 2.2, max: 8, step: 0.1, fmt: (v) => v.toFixed(1) },
    { key: 'cvS', label: 'Spread of the severity levels <span class="sub">(CV)</span>', min: 0, max: 0.8, step: 0.05, fmt: (v) => v.toFixed(2) },
    { key: 'cvF', label: 'Spread of the frequency levels <span class="sub">(CV)</span>', min: 0, max: 0.8, step: 0.05, fmt: (v) => v.toFixed(2) },
    { key: 'disp', label: 'Overdispersion d of the shock <span class="sub">(Var N = (1 + d) E N)</span>', min: 0, max: 5, step: 0.25, fmt: (v) => v.toFixed(2) },
    { key: 'J', label: 'Cohorts', min: 10, max: 100, step: 5, fmt: (v) => v },
    { key: 'spread', label: 'How unequal the volumes are', min: 0, max: 2, step: 0.25, fmt: (v) => v.toFixed(2) },
  ];
  for (const s of L_SLIDERS) {
    const row = document.createElement('div'); row.className = 'row';
    const id = 'ls-' + s.key;
    row.innerHTML = `<label for="${id}">${s.label}</label><input type="range" id="${id}" min="${s.min}" max="${s.max}" step="${s.step}" value="${ls[s.key]}"><output></output>`;
    $('l-sliders').appendChild(row);
    const inp = row.querySelector('input'), out = row.querySelector('output');
    const show = () => { out.textContent = s.fmt(+inp.value); };
    show();
    inp.addEventListener('input', () => { ls[s.key] = +inp.value; show(); lSchedule(); });
  }
  $('l-shock').addEventListener('change', (e) => { ls.shock = e.target.value; lSchedule(); });
  $('l-cuts').addEventListener('change', (e) => { ls.cuts = e.target.value.split(',').map(Number); lSchedule(); });
  const lSeed = $('l-seed');
  $('l-draw').addEventListener('click', () => { ls.seed++; lSeed.value = ls.seed; lRenderDraw(); });
  lSeed.addEventListener('change', () => {
    const v = Math.floor(+lSeed.value);
    ls.seed = Number.isFinite(v) && v >= 0 ? v : 1; lSeed.value = ls.seed; lRenderDraw();
  });
  let lWorld = null, lExact = null, lFloor = null, lData = null, lJob = 0;
  $('l-csv').addEventListener('click', () => { if (lData) download(`credibility-layers-seed${ls.seed}.csv`, LY.toCSV(lData)); });
  const L_NAMES = { unsplit: 'One z on the total (unsplit)', split: 'One z per layer (split)', matrix: 'Joint blend of the layers (matrix Z)', bandSplit: 'One z per size band (band split)', bandMatrix: 'Joint blend of the bands', freqSev: 'Frequency × severity (product)', pool: 'Collective only (z = 0)', own: 'Own experience only (z = 1)' };
  const BANDS = () => { const c = lWorld.params.cuts; return [`< ${c[0]}`, `${c[0]}–${c[1]}`, `≥ ${c[1]}`]; };

  function lRenderDraw() {
    const { level, data } = LY.draw(lWorld, E.rng(ls.seed));
    lData = data; hoReset('layers');
    const f = LY.fit(data), c = f.counts;
    lRenderBreakEven(f);
    const b = BANDS(), W = data.w.map((r) => r.reduce((s, x) => s + x, 0)), Wall = W.reduce((s, x) => s + x, 0);
    const nm = ['1–2', '1–3', '2–3'], r2 = (x) => (Number.isFinite(x) ? x.toFixed(2) : '–');
    const verdict = c.uncorrelated
      ? `no band pair is correlated beyond 2 SE (≈ ${r2(2 * c.se)}): the bands' noise is uncorrelated, so one z per band is the best blend <i>if</i> the band levels are uncorrelated too (${lean(LY.LEAN.diagonal)})`
      : `a band pair is correlated beyond 2 SE (≈ ${r2(2 * c.se)}): a shock shared by the bands, so the bands' noise is correlated and one z per band leaves information unused`;
    $('l-check').innerHTML = `<p class="sub" style="margin:10px 0 4px"><b>Band-count check</b> (data only): year-to-year covariance of each cohort's claim counts per band, pooled over cohorts. Dispersion = variance ÷ mean (1 for Poisson counts).</p>
      <div class="tablewrap"><table><thead><tr><th>Band</th>${b.map((x) => `<th>${x}</th>`).join('')}</tr></thead><tbody>
      <tr><td>Claims per 100 of volume</td>${c.f.map((x) => `<td>${(100 * x).toFixed(2)}</td>`).join('')}</tr>
      <tr><td>Dispersion</td>${c.disp.map((x) => `<td>${r2(x)}</td>`).join('')}</tr></tbody></table></div>
      <div class="tablewrap"><table><thead><tr><th>Band pair</th>${nm.map((x) => `<th>${x}</th>`).join('')}</tr></thead><tbody>
      <tr><td>Correlation of the counts</td>${c.pairs.map((q) => `<td>${r2(q.r)}</td>`).join('')}</tr>
      <tr><td>… of the band losses</td>${c.pairs.map((q) => `<td>${r2(q.lossR)}</td>`).join('')}</tr>
      <tr><td>… of the band levels (Λ̂, raw)</td>${c.pairs.map((q) => `<td>${r2(q.levelR)}</td>`).join('')}</tr></tbody></table></div>
      <p class="sub" style="margin:4px 0 0">Verdict: ${verdict}. <span class="badge proved">proved</span> With a claim stream per band, the band totals' covariance is the counts' covariance times the mean band functions, whatever the count law (${lean(LY.LEAN.streams)}, ): overdispersion within a band does not correlate bands, a shared shock does. One stream with sizes sorted into bands is uncorrelated iff the count is equidispersed (${lean(LY.LEAN.disjoint)}). Layer slices of the same claims always correlate (${lean(LY.LEAN.csum)}). Level correlation is a separate condition: a cohort with more claims has more in every band.</p>`;
    const err = (id) => Math.sqrt(f.rates[id].reduce((s, x, j) => s + W[j] * (x - level[j]) ** 2, 0) / Wall);
    const order = W.map((_, j) => j).sort((a, b2) => W[a] - W[b2]), jm = order[Math.floor(order.length / 2)], jx = order[order.length - 1];
    const zt = (j) => `<table class="mtab"><tbody>${f.z.matrix[j].map((row) => `<tr>${row.map((x) => `<td>${x.toFixed(2)}</td>`).join('')}</tr>`).join('')}</tbody></table>`;
    $('l-z').innerHTML = `<p class="sub" style="margin:10px 0 4px"><b>Credibility per layer</b> (this draw): split's own z per layer next to the joint blend's matrix Ẑ (rows: the layer priced; columns: the layer read). Off the diagonal a layer borrows from the others; unsplit uses one z for all.</p>
      <div class="tablewrap"><table><thead><tr><th>Cohort</th><th>Volume</th><th>Unsplit z</th><th>Split z per layer</th><th>Matrix Ẑ</th></tr></thead><tbody>
      ${[jm, jx].map((j) => `<tr><td>${j === jm ? 'median' : 'largest'}</td><td>${W[j].toFixed(0)}</td><td>${f.z.unsplit[j].toFixed(2)}</td><td>${f.z.split[j].map((z) => z.toFixed(2)).join(' / ')}</td><td>${zt(j)}</td></tr>`).join('')}
      </tbody></table></div>
      <p class="sub" style="margin:4px 0 0">Root mean square error of the total, this draw, volume-weighted (true mean pure premium ${(level.reduce((s, x, j) => s + W[j] * x, 0) / Wall).toFixed(3)}): ${LY.FITS.map((g) => `${g.id === 'matrix' ? '<b>' : ''}${g.name.replace(/ \(.*\)$/, '')} ${err(g.id).toFixed(3)}${g.id === 'matrix' ? '</b>' : ''}`).join('; ')}.</p>`;
  }

  /** Decide: split or the joint blend, by the break-even J − 1 > (P + 1)q/β from the fitted moments (Finding 63). */
  function lRenderBreakEven(f) {
    const be = LY.breakEven(f), t = LY.breakEvenMoments(lExact.layers.Lam, lExact.layers.S, lWorld.w.map((r) => r.reduce((s, x) => s + x, 0)), lWorld.J, lWorld.T);
    const js = (x) => (Number.isFinite(x) ? Math.ceil(x).toString() : '∞'), fl = (b, x) => (b.floor > 0 ? `${(100 * x / b.floor).toFixed(0)}%` : '–');
    const near = be.margin > 0.5 && be.margin < 2;
    const verdict = !Number.isFinite(be.Jstar)
      ? '<b>One z per layer (split)</b>: the fitted moments show no coupling between the layers, so split is already the best blend'
      : `<b>${be.choice === 'matrix' ? 'Joint blend of the layers (matrix Z)' : 'One z per layer (split)'}</b>: ${be.J} cohorts ${be.choice === 'matrix' ? 'exceed' : 'fall short of'} the break-even of ${js(be.Jstar)}${near ? '. Close to it, though: there the two are about even on average (on the Wisconsin property fund’s layers the joint blend was ahead in 92% of refits, but tied in the mean)' : ''}`;
    $('l-be').innerHTML = `<p class="sub" style="margin:0 0 6px"><b>Split or the joint blend?</b> With the true moments the joint blend always wins, but it must estimate the layers' whole covariance, and that price falls only like (P + 1)/J. Split pays less for its fit but keeps a bias β that no number of cohorts removes, because layer slices of the same claims have correlated noise. So the joint blend wins once there are enough cohorts: J − 1 &gt; (P + 1)q/β, with q = (S̄a)ᵀG⁻¹(S̄a) and everything computed from this data set's fitted moments (Λ̂ = B − Ŝ, projected to a valid covariance).</p>
      <div class="tablewrap"><table><thead><tr><th></th><th>From the data (fitted)</th><th>Truth <span class="sub">(for comparison)</span></th></tr></thead><tbody>
      <tr><td>Split's bias β, % of the joint blend's floor</td><td>${fl(be, be.beta)}</td><td>${fl(t, t.beta)}</td></tr>
      <tr><td>Joint blend's first-order price at J = ${be.J}</td><td>${fl(be, be.price)}</td><td>${fl(t, t.price)}</td></tr>
      <tr><td>Break-even J* = 1 + (P + 1)q/β</td><td>${js(be.Jstar)}</td><td>${js(t.Jstar)}</td></tr></tbody></table></div>
      <p class="sub" style="margin:6px 0 0">Recommendation: ${verdict}. <span class="badge proved">proved</span> The expected price (${lean(LY.LEAN.price)}: second moments of sample covariances, no distribution; the fourth-cumulant part is left out) and split's positive bias (${lean(LY.LEAN.excess)}). <span class="badge open">not proved yet</span> The rule itself is first order and conservative: split also pays to fit its diagonals, and in simulations the joint blend already wins at about half of J*. Fitted J* is noisy with few cohorts (press Draw to see it move), and unequal volumes are outside the proof (J − 1 stands in for an effective count). Accuracy above shows how the two actually compare in this world.</p>`;
  }

  function lRenderFloor() {
    const fl = lFloor, m = fl.matrix.mean, ids = ['matrix', 'split', 'unsplit', 'bandSplit', 'bandMatrix', 'own', 'pool'];
    $('l-floor').innerHTML = `<table><thead><tr><th>Blend, true Λ and S̄</th><th>Error, % of the joint blend</th></tr></thead><tbody>` +
      ids.map((id) => `<tr><td>${L_NAMES[id]}</td><td>${(100 * fl[id].mean / m).toFixed(1)}</td></tr>`).join('') +
      `</tbody></table><p class="sub" style="margin:4px 0 0">Volume-weighted mean squared error of the total pure premium. <span class="badge proved">proved</span> Unsplit (Z = zI) and split (Z diagonal) are particular matrices, so the joint blend is at least as good for the total in every world (${lean(LY.LEAN.matrixSplit)}, ${lean(LY.LEAN.matrixUnsplit)}); between split and unsplit there is no order (${lean(LY.LEAN.splitEx)}, ${lean(LY.LEAN.unsplitEx)}): split wins with heavy tails, unsplit can win when the layers' levels move together and their noises are comparable (try α = 8, bounds 3 and 8, a shared shock with d = 5). Bands and layers are different coordinates, so their joint blends differ a little. Expectations over the levels: ${lWorld.params.nLevels.toLocaleString('en')} cohorts drawn with a fixed seed; the within-cohort moments are closed forms.</p>`;
  }

  const LN = 200, LCHUNK = 20;
  function lRenderMany() {
    const my = ++lJob, acc = {}, ids = LY.FITS.map((g) => g.id);
    let done = 0;
    const step = () => {
      if (my !== lJob) return;
      const part = LY.simulate(lWorld, LCHUNK, 1000 + done);
      for (const id of ids) acc[id] = (acc[id] || []).concat([part[id]]);
      acc.counts = (acc.counts || []).concat([part.counts]);
      done += LCHUNK;
      if (done < LN) { $('l-many-sub').textContent = `Computing… ${done} of ${LN} draws`; setTimeout(step, 0); return; }
      const fm = lFloor.matrix.mean, mean = (a) => a.reduce((s, x) => s + x, 0) / a.length;
      const se = (a) => Math.sqrt(a.reduce((s, x) => s + x.se * x.se, 0)) / a.length;
      $('l-many-sub').innerHTML = `${LN} draws from this world. Volume-weighted squared error of the total pure premium in % of the joint blend with the true moments (100). The fits estimate Λ, S and the collective from the data.`;
      const cr = acc.counts[0].r.map((_, i) => mean(acc.counts.map((x) => x.r[i]))), dp = acc.counts[0].disp.map((_, i) => mean(acc.counts.map((x) => x.disp[i])));
      floorBars($('l-chart'), ids.map((id) => ({ label: L_NAMES[id], v: 100 * mean(acc[id].map((x) => x.mse)) / fm, e: 100 * se(acc[id]) / fm, kind: id === 'matrix' ? 'fit' : id === 'split' ? 'ref' : 'other' }))
        .concat([{ label: 'Floor: joint blend, true moments', v: 100, kind: 'floor' }]));
      $('l-many').innerHTML = `<table><thead><tr><th>Fit (data only)</th><th>Error</th><th>± SE</th><th>Floor (true moments)</th></tr></thead><tbody>` +
        ids.map((id) => `<tr${id === 'matrix' ? ' style="font-weight:600"' : ''}><td>${L_NAMES[id]}</td><td>${(100 * mean(acc[id].map((x) => x.mse)) / fm).toFixed(0)}</td><td>${(100 * se(acc[id]) / fm).toFixed(0)}</td><td>${lFloor[id] ? (100 * lFloor[id].mean / fm).toFixed(0) : '–'}</td></tr>`).join('') +
        `</tbody></table><p class="sub" style="margin:4px 0 0">Mean over the draws of the band-count check: correlations ${cr.map((x) => x.toFixed(3)).join(' / ')} (pairs 1–2, 1–3, 2–3), dispersions ${dp.map((x) => x.toFixed(2)).join(' / ')}. On the Wisconsin property fund: split beat unsplit on mean absolute error, the joint blend was no better than split (Λ̂ ≈ 0 above the first layer), and the band counts were overdispersed 2–3× yet uncorrelated: the "one per band" shock.</p>`;
    };
    setTimeout(step, 0);
  }

  let lPending = null;
  function lSchedule() { clearTimeout(lPending); lPending = setTimeout(lUpdate, 150); }
  function lUpdate() {
    lWorld = LY.makeWorld({ alpha: ls.alpha, cvF: ls.cvF, cvS: ls.cvS, disp: ls.disp, J: ls.J, spread: ls.spread, shock: ls.shock, cuts: ls.cuts, nLevels: 8000 });
    lExact = LY.exact(lWorld); lFloor = LY.floors(lWorld, lExact);
    lRenderDraw(); lRenderFloor(); lRenderMany();
  }

  // ---------- the product's exact error (Layers.productMse; Findings 71–72)
  const ps = { lambda: 0.2, cvF: 0.6, W: 40, cvY: 0.5, sigma: 1.5 };
  const P_SLIDERS = [
    { key: 'lambda', label: 'Claims per unit of volume λ', min: 0.05, max: 1, step: 0.05, fmt: (v) => v.toFixed(2) },
    { key: 'cvF', label: 'Spread of the frequency levels <span class="sub">(CV φ)</span>', min: 0.05, max: 1.5, step: 0.05, fmt: (v) => v.toFixed(2) },
    { key: 'W', label: 'Volume of the cohort W', min: 1, max: 2000, step: 1, fmt: (v) => v },
    { key: 'cvY', label: 'Spread of the severity levels <span class="sub">(CV ψ)</span>', min: 0.05, max: 2, step: 0.05, fmt: (v) => v.toFixed(2) },
    { key: 'sigma', label: 'Per-claim spread <span class="sub">(σ / mean claim)</span>', min: 0.1, max: 4, step: 0.1, fmt: (v) => v.toFixed(1) },
  ];
  function pRender() {
    const r = LY.productMse(ps), rm = (m) => Math.sqrt(m) / ps.lambda;
    const rows = [0.1, 0.25, 0.5, 1, 2].map((c) => { const x = LY.productMse(Object.assign({}, ps, { cvY: c })); return `<tr><td>${c}</td><td>${x.ratio.toFixed(3)}</td></tr>`; }).join('');
    $('p-out').innerHTML = `<table><thead><tr><th></th><th>Root error, % of the mean pure premium</th></tr></thead><tbody>
      <tr><td>Product φ̂ψ̂</td><td>${pct(rm(r.product), 1)}</td></tr><tr><td>One z on the totals</td><td>${pct(rm(r.totals), 1)}</td></tr></tbody></table>
      <p class="sub" style="margin:6px 0 0">Mean squared error: product ÷ totals = <b>${r.ratio.toFixed(3)}</b>; the product saves ${pct(r.gap / r.totals, 1)} of the totals’ squared error. The two coincide where CV ψ = CV φ · σ (here ${r.cvEqual.toFixed(2)}): k = σ²/τ<sub>Y</sub>² = ${r.k.toFixed(2)} against α = 1/CV φ² = ${r.alpha.toFixed(2)}. Ratio at other severity spreads (others as set):</p>
      <table><thead><tr><th>CV ψ</th><th>product ÷ totals</th></tr></thead><tbody>${rows}</tbody></table>
      <p class="sub" style="margin:6px 0 0"><span class="badge proved">proved</span> The error given the claim count (${lean(LY.LEAN.purePremium)}) and the ranking, never above 1 when the frequency posterior mean is affine in the count, as under Poisson–gamma (${lean(LY.LEAN.splitTotals)}). Not shown: a heavy “few bad risks” frequency mix can put the totals a few percent ahead (Finding 72), and this card does not draw it.</p>`;
  }
  for (const s of P_SLIDERS) {
    const row = document.createElement('div'); row.className = 'row';
    const id = 'ps-' + s.key;
    row.innerHTML = `<label for="${id}">${s.label}</label><input type="range" id="${id}" min="${s.min}" max="${s.max}" step="${s.step}" value="${ps[s.key]}"><output></output>`;
    $('p-sliders').appendChild(row);
    const inp = row.querySelector('input'), out = row.querySelector('output');
    const show = () => { out.textContent = s.fmt(+inp.value); };
    show();
    inp.addEventListener('input', () => { ps[s.key] = +inp.value; show(); pRender(); });
  }
  pRender();

    return { start: () => { lUpdate(); holdoutPanel('layers', { a: 'split', b: 'unsplit', data: () => lData, world: () => lWorld, seed: () => ls.seed }); }, redraw: () => {} };
  }
  root.UILayers = { init };
})(typeof window !== 'undefined' ? window : globalThis);
