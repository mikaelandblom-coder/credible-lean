// Table (crossed) tab UI: the world, the draw, the fit, the weights card, the many-draws panel. Moved out of
// index.html (PLAN-ultimates R4). The page passes its helpers once through init and gets back { start, redraw }
// for its WORLDS table; the maths lives in crossed.js.
'use strict';
(function (root) {
  function init(ctx) {
    const { E, $, esc, pct, lean, download, warnBlock, floorBars, hoReset, holdoutPanel } = ctx;
  // ---------- crossed levels (app/crossed.js: world, then the fit from the data alone)
  const CR = window.Crossed;
  const cs = { nr: 4, nc: 3, alpha: 0.06, beta: 0.10, gamma: 0.04, rho: 0, spread: 0, volume: 500, missing: false, weights: 'iv', trunc: 'clip', method: 'reml', seed: 1 };
  const C_SLIDERS = [
    { key: 'nr', label: 'Rows <span class="sub">(countries)</span>', min: 2, max: 6, step: 1, fmt: (v) => v },
    { key: 'nc', label: 'Columns <span class="sub">(car types)</span>', min: 2, max: 6, step: 1, fmt: (v) => v },
    { key: 'alpha', label: 'Row effects α', min: 0, max: 0.15, step: 0.01, fmt: (v) => v.toFixed(2) },
    { key: 'beta', label: 'Column effects β', min: 0, max: 0.15, step: 0.01, fmt: (v) => v.toFixed(2) },
    { key: 'gamma', label: 'Cell effects γ', min: 0, max: 0.15, step: 0.01, fmt: (v) => v.toFixed(2) },
    { key: 'rho', label: 'Noise correlation ρ <span class="sub">(within a year)</span>', min: 0, max: 0.9, step: 0.05, fmt: (v) => v.toFixed(2) },
    { key: 'spread', label: 'How unequal the volumes are <span class="sub">(0: a balanced table)</span>', min: 0, max: 1.5, step: 0.25, fmt: (v) => v.toFixed(2) },
  ];
  for (const s of C_SLIDERS) {
    const row = document.createElement('div'); row.className = 'row';
    const id = 'cs-' + s.key;
    row.innerHTML = `<label for="${id}">${s.label}</label><input type="range" id="${id}" min="${s.min}" max="${s.max}" step="${s.step}" value="${cs[s.key]}"><output></output>`;
    $('c-sliders').appendChild(row);
    const inp = row.querySelector('input'), out = row.querySelector('output');
    const show = () => { out.textContent = s.fmt(+inp.value); };
    show();
    inp.addEventListener('input', () => { cs[s.key] = +inp.value; show(); cUpdate(); });
  }
  $('c-missing').addEventListener('change', (e) => { cs.missing = e.target.checked; cUpdate(); });
  $('c-volume').addEventListener('change', (e) => { cs.volume = +e.target.value; cUpdate(); });
  $('c-weights').addEventListener('change', (e) => { cs.weights = e.target.value; cRenderDraw(); cRenderMany(); });
  $('c-trunc').addEventListener('change', (e) => { cs.trunc = e.target.value; cRenderDraw(); cRenderMany(); });
  $('c-method').addEventListener('change', (e) => { cs.method = e.target.value; cRenderDraw(); cRenderMany(); });
  const cSeed = $('c-seed');
  $('c-draw').addEventListener('click', () => { cs.seed++; cSeed.value = cs.seed; cRenderDraw(); });
  cSeed.addEventListener('change', () => {
    const v = Math.floor(+cSeed.value);
    cs.seed = Number.isFinite(v) && v >= 0 ? v : 1; cSeed.value = cs.seed; cRenderDraw();
  });
  let cWorld = null, cExact = null, cData = null;
  $('c-csv').addEventListener('click', () => { if (cData) download(`credibility-crossed-seed${cs.seed}.csv`, CR.toCSV(cData)); });
  const r3 = (x) => (Number.isFinite(x) ? x.toFixed(3) : '–');
  const v4 = (x) => (Number.isFinite(x) ? (x * 1e4).toFixed(1) : '–'); // variances in units of 10⁻⁴
  const cellName = (j) => `${cWorld.row[j] + 1},${cWorld.col[j] + 1}`;

  function cRenderDraw() {
    const w = cWorld, { levels, data } = CR.draw(w, E.rng(cs.seed));
    cData = data; hoReset('crossed');
    const f = CR.fit(data, { weights: cs.weights, trunc: cs.trunc, method: cs.method }), th = CR.thesisFit(data);
    warnBlock($('c-warn'), f.warnings.map(esc), cs.weights === 'anova' && cs.rho > 0 ? [`ANOVA under correlated noise: its noise correction leaves out the cross term 2σ̂ᵢⱼ, so the pools come out too low by the noise covariances, and in a balanced table all of it lands on γ̂² (${lean('Model.anovaStat_unbiasedMean')}). The pair estimators keep the term and are unbiased for any noise correlation.`] : []);
    // the table: per cell the truth, the own mean, the crossed rate, the thesis rate
    let h = `<p class="sub" style="margin:10px 0 4px"><b>The table</b> (per cell: true level μ; own mean μ̂; <span style="color:var(--fit)">crossed fit</span>; <span style="color:var(--ref)">thesis fit</span>)</p><div class="tablewrap"><table class="mtab"><thead><tr><th></th>${Array.from({ length: w.nc }, (_, c) => `<th>Col ${c + 1}</th>`).join('')}</tr></thead><tbody>`;
    for (let a = 0; a < w.nr; a++) {
      h += `<tr><td>Row ${a + 1}</td>`;
      for (let c = 0; c < w.nc; c++) {
        const j = a * w.nc + c, k = f.idx.indexOf(j);
        h += `<td>${r3(levels[j])}<span class="sub">${k >= 0 ? r3(f.m[k]) : 'no data'}</span><span class="sub" style="color:var(--fit)">${r3(f.rates[j])}</span><span class="sub" style="color:var(--ref)">${r3(th.rates[j])}</span></td>`;
      }
      h += '</tr>';
    }
    const err = (rates, o) => Math.sqrt(rates.reduce((s, x, j) => s + ((f.idx.includes(j)) === o ? (x - levels[j]) ** 2 : 0), 0) / (o ? f.idx.length : Math.max(w.miss.length, 1)));
    h += `</tbody></table></div><p class="sub" style="margin:4px 0 0">This draw, root mean square error over the observed cells: crossed fit ${pct(err(f.rates, true), 2)}, thesis fit ${pct(err(th.rates, true), 2)}, own means ${pct(Math.sqrt(f.idx.reduce((s, j, k) => s + (f.m[k] - levels[j]) ** 2, 0) / f.idx.length), 2)}${w.miss.length ? `; the cell without data: crossed ${pct(err(f.rates, false), 2)}, thesis (μ̂ only) ${pct(err(th.rates, false), 2)}` : ''}.</p>`;
    $('c-grid').innerHTML = h;
    // the three variances
    const t = w.truth, names = ['α² (row)', 'β² (column)', 'γ² (cell)'], tv = [t.alpha2, t.beta2, t.gamma2];
    $('c-var').innerHTML = `<p class="sub" style="margin:10px 0 4px"><b>Variances</b> (×10⁻⁴) from the pools of pairs: ${f.count.r} in the same row, ${f.count.c} in the same column, ${f.count.n} in neither</p><table><thead><tr><th></th>${names.map((n) => `<th>${n}</th>`).join('')}</tr></thead><tbody>` +
      `<tr><td>From the pools</td>${f.raw.map((x) => `<td>${v4(x)}</td>`).join('')}</tr>${f.method === 'reml' ? `<tr><td>Pools, truncated (REML's start)</td>${f.pooled.map((x) => `<td>${v4(x)}</td>`).join('')}</tr>` : ''}<tr><td>Used${f.method === 'reml' ? ' (REML)' : ''}</td>${f.theta.map((x) => `<td>${v4(x)}</td>`).join('')}</tr><tr><td>True</td>${tv.map((x) => `<td>${v4(x)}</td>`).join('')}</tr></tbody></table>` +
      `<p class="sub" style="margin:4px 0 0">Thesis fit: one τ̂² = ${v4(th.tau2)} for all cells (true α² + β² + γ² = ${v4(tv[0] + tv[1] + tv[2])}); noise ρ̂ = ${f.rho.toFixed(2)}.</p>`;
    // Finding 137 (b): against a known tariff what counts is that the level variances are misjudged alike.
    const q = E.levelCheck([0, 1, 2].map((k) => ({ name: names[k], truth: tv[k], working: f.theta[k] })), f.idx.map((i) => f.idx.map((j) => w.truth.Sigma[i][j])), f.Sig);
    const rt = (x) => (Number.isFinite(x) ? x.toFixed(x < 10 ? 2 : 0) : '∞');
    if (q.parts.length) {
      const verdict = !q.within ? '<span class="hyp bad">✗ not within a factor two of each other</span>'
        : !q.independent ? '<span class="hyp ok">✓ within a factor two of each other</span> <span class="sub">but not covered: the fitted noise is correlated</span>'
          : !q.noiseOK ? '<span class="hyp ok">✓ within a factor two of each other</span> <span class="hyp bad">✗ the noise is understated too much for them</span>'
            : '<span class="hyp ok">✓ within a factor two of each other, noise not understated too much</span>';
      $('c-var').insertAdjacentHTML('beforeend', `<p class="sub" style="margin:6px 0 0"><b>True ÷ fitted</b>: ${q.parts.map((x) => `${x.name} ${rt(x.ratio)}`).join(', ')}. ${verdict}. Against a <i>known tariff</i>, variances fixed beforehand never do worse for a cell or a total when these lie within a factor two of each other, the pattern of the noise is right and independent (${lean('Crossed.predMse_blup_crossed_le_tariff')}, Finding 137). <b>Not a guarantee for this fit:</b> its variances were fitted from the same data.</p>`);
    }
    // weights of one cell's prediction: the relativity at work
    const j0 = 0, c0 = f.cells[j0], nm = cellName(j0);
    let wt = `<p class="sub" style="margin:10px 0 4px"><b>Weights for cell ${nm}</b> on the other cells' means (crossed fit; <span class="sub" style="display:inline">fitted best blend below</span>). Same row and same column count more than the rest${w.miss.length ? '; the cell has no data of its own' : ''}; a cell in neither can get a negative weight: cell ≈ same row + same column − opposite.</p><div class="tablewrap"><table class="mtab"><thead><tr><th></th>${Array.from({ length: w.nc }, (_, c) => `<th>Col ${c + 1}</th>`).join('')}</tr></thead><tbody>`;
    for (let a = 0; a < w.nr; a++) {
      wt += `<tr><td>Row ${a + 1}</td>`;
      for (let c = 0; c < w.nc; c++) {
        const j = a * w.nc + c, k = f.idx.indexOf(j);
        const col = (x) => (x < 0 ? 'var(--warn)' : 'inherit');
        wt += k < 0 ? '<td class="sub">no data</td>' : `<td><span style="color:${col(c0.full[k])}">${c0.full[k].toFixed(3)}</span><span class="sub">${c0.blend[k].toFixed(3)}</span></td>`;
      }
      wt += '</tr>';
    }
    $('c-weightsTab').innerHTML = wt + '</tbody></table></div>';
    $('c-steps').innerHTML = '<p class="sub" style="margin:10px 0 2px"><b>Fitting steps</b></p>' + f.steps.map((s) => {
      const badge = s.badge === 'proved' ? '<span class="badge proved">proved</span>' : '<span class="badge open">not proved yet</span>';
      return `<div class="step"><div class="step-head"><span class="step-name">${esc(s.name)}</span>${badge}</div>${s.lean ? `<div class="sub">${lean(s.lean)}</div>` : ''}${s.note ? `<div class="sub">${esc(s.note)}</div>` : ''}</div>`;
    }).join('') + '<p class="sub" style="margin:4px 0 0">Unbiased before the truncation; the rates plug the estimates into a formula that is optimal for the true parameters (not proved for the plug-in).</p>';
  }

  function cRenderLayers() {
    const ex = cExact, ly = ex.layers, n = cWorld.obs.length;
    let h = `<p class="sub" style="margin:0 0 4px">Summed mean squared error over the ${n} observed cells, ×10⁻⁴: the best linear unbiased predictor with the true <i>K</i> and <i>L</i> (the floor, ${lean('Core.blup_optimal')}) ${v4(ex.full)}; the best blend <i>z</i>ⱼμ̂ⱼ + (1 − <i>z</i>ⱼ)μ̂, eq. (26) for this <i>L</i> (${lean('Core.levelMoments_bestZ_eq')}) ${v4(ex.blend)}: <b>+${pct(ex.blend / ex.full - 1, 1)}</b>. One credibility factor per cell cannot weigh the row, the column and the cell separately.</p>`;
    if (ly) {
      h += `<table><thead><tr><th>Layer</th><th>Dimension</th><th>Signal λ (×10⁻⁴)</th><th>Its z</th><th>Blend z̄</th><th>Blend's excess (×10⁻⁴)</th></tr></thead><tbody>` +
        ly.layers.map((l) => `<tr><td>${l.name}</td><td>${l.m}</td><td>${v4(l.lambda)}</td><td>${l.z.toFixed(3)}</td><td>${ly.zbar.toFixed(3)}</td><td>${v4(l.loss)}</td></tr>`).join('') +
        `<tr><td>Total</td><td></td><td></td><td></td><td></td><td>${v4(ly.excess)}</td></tr></tbody></table>` +
        `<p class="sub" style="margin:4px 0 0"><span class="badge proved">proved</span> ${lean('Crossed.blup_balancedρ')}, ${lean('Crossed.sum_linMse_blendρ')}: in a balanced table the best predictor is the two-way table μ̂ + z<sub>r</sub>(row mean − μ̂) + z<sub>c</sub>(column mean − μ̂) + z<sub>i</sub>(cell − row − column + μ̂), each layer with its own z = λ/(λ + σ²(1 − ρ)/w*). The blend uses one z̄ for all three and loses (λ + σ²(1 − ρ)/w*)(z̄ − z)² per dimension of each layer. Common noise cancels in every contrast, so ρ raises all three factors.</p>`;
    } else h += `<p class="sub" style="margin:0">Per layer only for a balanced table (equal volumes, every cell observed): set the volume spread to 0${cWorld.miss.length ? ' and give every cell data' : ''}. The total above is exact for any table.</p>`;
    if (cWorld.miss.length) {
      const c = ex.cells[0];
      h += `<p class="sub" style="margin:8px 0 0"><b>The cell without data</b> (${cellName(0)}): typical error ${pct(Math.sqrt(c.mseFull), 2)} from its row and column, against ${pct(Math.sqrt(c.mseBlend), 2)} for the collective mean, the most a blend can give it. Its level still has covariance α² with its row and β² with its column; only its own effect γ² is seen nowhere. <span class="badge proved">proved</span> for a 2×2 table: ${lean('Crossed.missing_blup')}, ${lean('Crossed.missing_predMse')}; any table: ${lean('Core.blup_optimal')}.</p>`;
    }
    $('c-layers').innerHTML = h;
  }

  const CN = 300, CCHUNK = 20;
  let cJob = 0;
  function cRenderMany() {
    const my = ++cJob, w = cWorld, acc = { obs: {}, miss: {}, raw: {}, used: {} };
    let done = 0;
    $('c-many-sub').textContent = `Computing ${CN} draws…`;
    const step = () => {
      if (my !== cJob) return;
      const part = CR.simulate(w, CCHUNK, (cs.seed * 7919 + 31 + done) >>> 0);
      for (const key in part) for (const id in part[key]) acc[key][id] = (acc[key][id] || []).concat(part[key][id]);
      done += CCHUNK;
      if (done < CN) { $('c-many-sub').textContent = `Computing… ${done} of ${CN} draws`; setTimeout(step, 0); return; }
      const mean = (a) => a.reduce((s, x) => s + x, 0) / a.length;
      const fl = mean(acc.obs.floor), flm = w.miss.length ? mean(acc.miss.floor) : NaN;
      const sel = cs.method === 'reml' ? 'reml' : `${cs.weights}-${cs.weights === 'anova' ? 'clip' : cs.trunc}`;
      const label = { 'equal-clip': 'Crossed: equal weights, set to 0', 'equal-nnls': 'Crossed: equal weights, least squares ≥ 0', 'vol-clip': 'Crossed: ∝ wᵢ*wⱼ*, set to 0', 'vol-nnls': 'Crossed: ∝ wᵢ*wⱼ*, least squares ≥ 0', 'iv-clip': 'Crossed: inverse-variance weights, set to 0', 'iv-nnls': 'Crossed: inverse-variance weights, least squares ≥ 0', 'anova-clip': 'Crossed: ANOVA (Dannenburg), set to 0', reml: 'Crossed: REML from inverse variance, set to 0', thesis: 'Thesis fit (corrBS: no rows or columns)', floorBlend: 'Best blend, true parameters', floor: 'Floor: best predictor, true parameters' };
      const ids = CR.VARIANTS.map((v) => v.id).concat(['thesis', 'floorBlend', 'floor']);
      $('c-many-sub').innerHTML = `${CN} draws from this world. Summed squared error of the rates in % of the floor (100 = the best linear unbiased predictor with the true parameters); the cell without data on its own. Highlighted: the settings chosen above.`;
      floorBars($('c-chart'), [[sel, 'fit', 'Crossed fit, settings above'], ['thesis', 'ref', 'Thesis fit (cells only)'], ['floorBlend', 'other', 'Best blend, true parameters'], ['floor', 'floor', 'Floor: best predictor, true parameters']]
        .map(([id, kind, lab]) => ({ label: lab, v: 100 * mean(acc.obs[id]) / fl, kind })));
      $('c-many').innerHTML = `<table><thead><tr><th>Fit</th><th>Observed cells</th>${w.miss.length ? '<th>Cell without data</th>' : ''}</tr></thead><tbody>` +
        ids.map((id) => `<tr${id === sel ? ' style="font-weight:600"' : ''}><td>${label[id]}</td><td>${(100 * mean(acc.obs[id]) / fl).toFixed(0)}</td>${w.miss.length ? `<td>${(100 * mean(acc.miss[id]) / flm).toFixed(0)}</td>` : ''}</tr>`).join('') + '</tbody></table>';
      const t = w.truth, tv = [t.alpha2, t.beta2, t.gamma2], tau2 = tv[0] + tv[1] + tv[2];
      const row = (id, key) => [0, 1, 2].map((k) => `<td>${(100 * mean(acc[key][id].map((e) => e[k])) / tau2).toFixed(1)}</td>`).join('');
      const negP = (id) => (100 * mean(acc.raw[id].map((e) => (e.some((x, k) => x + tv[k] < 0) ? 1 : 0)))).toFixed(0);
      const rmse = (id) => (100 * Math.sqrt(mean(acc.used[id].map((e) => e.reduce((s, x) => s + x * x, 0)))) / tau2).toFixed(0);
      $('c-bias').innerHTML = `<p class="sub" style="margin:10px 0 4px"><b>The variances</b>: mean error from the pools (bias) in % of α² + β² + γ²; the root mean square error after truncation, same units</p><table><thead><tr><th>Pools</th><th>α̂²</th><th>β̂²</th><th>γ̂²</th><th>Draws with one < 0</th><th>RMSE, set to 0</th><th>RMSE, least squares</th><th>RMSE, REML</th></tr></thead><tbody>` +
        [['iv', 'Inverse variance'], ['equal', 'Equal weights'], ['vol', '∝ wᵢ*wⱼ*'], ['anova', 'ANOVA']].map(([k, n]) => `<tr><td>${n}</td>${row(`${k}-clip`, 'raw')}<td>${negP(`${k}-clip`)}%</td><td>${rmse(`${k}-clip`)}</td><td>${k === 'anova' ? '–' : rmse(`${k}-nnls`)}</td><td>${k === 'iv' ? rmse('reml') : '–'}</td></tr>`).join('') +
        `</tbody></table><p class="sub" style="margin:4px 0 0">Fixed weights (equal, volume) are unbiased for any noise correlation (${lean('Model.crossed_unbiasedMean')}); inverse-variance weights come from the same data, so only nearly; ANOVA is biased when ρ > 0. Inverse variance is the default because its rates are the most accurate, not its variances. The bias column is a Monte Carlo mean (± a few % at ${CN} draws). Both truncations are projections onto valid values, so in their own metric never further from the truth (${lean('ConeProjection.hsq_proj_le')}). "Draws with one < 0": how often at least one raw estimate came out negative and had to be truncated. REML starts from the inverse-variance pools and maximizes a normal working likelihood of the cell means; it is the default because its rates beat the pools' in 69 of 128 small-table worlds and 48 of 96 larger ones and were never more than 5 points of the floor worse, but nothing about it is proved yet.${cWorld.nr === 2 && cWorld.nc === 2 ? ` In a 2×2 table each variance rests on one degree of freedom: no unbiased estimate has a standard deviation below √2 times the true value, at any volume (${lean('CrossedSmall.sq_le_trace_row')}).` : ''}</p>`;
    };
    setTimeout(step, 0);
  }

  let cPending = null;
  function cUpdate() {
    cWorld = CR.makeWorld({ nr: cs.nr, nc: cs.nc, alpha: cs.alpha, beta: cs.beta, gamma: cs.gamma, rho: cs.rho, spread: cs.spread, volume: cs.volume, missing: cs.missing });
    cExact = CR.exact(cWorld);
    cRenderDraw(); cRenderLayers();
    clearTimeout(cPending); cPending = setTimeout(cRenderMany, 150);
  }

    return { start: () => { cUpdate(); holdoutPanel('crossed', { a: 'crossed', b: 'thesis', data: () => cData, world: () => cWorld, seed: () => cs.seed, fitOpts: () => ({ weights: cs.weights, trunc: cs.trunc, method: cs.method }) }); }, redraw: () => {} };
  }
  root.UICrossed = { init };
})(typeof window !== 'undefined' ? window : globalThis);
