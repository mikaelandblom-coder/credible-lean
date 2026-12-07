// Trend lines tab UI: the world, the draw, the fits and the many-draws panel. Moved out of index.html
// (PLAN-ultimates R5). The page passes its helpers once through init and gets back { start, redraw } for its
// WORLDS table; the maths lives in lines.js.
'use strict';
(function (root) {
  function init(ctx) {
    const { E, $, pct, lean, download, floorBars, hoReset, holdoutPanel } = ctx;
  // ---------- cohort trend lines (app/lines.js: world, the fits from the data alone, the joint floor)
  const TL = window.Lines;
  const ts = { J: 20, T: 6, tauB: 0.02, rAB: 0, rho: 0, spread: 1, volNoise: 0, volume: 100, seed: 1 };
  const T_SLIDERS = [
    { key: 'tauB', label: 'Spread of the cohorts’ slopes τ<sub>b</sub> <span class="sub">(per year; level spread τ<sub>a</sub> = 10%)</span>', min: 0, max: 0.05, step: 0.005, fmt: (v) => pct(v, 1) },
    { key: 'rAB', label: 'Correlation of level and slope r', min: -0.9, max: 0.9, step: 0.1, fmt: (v) => v.toFixed(1) },
    { key: 'rho', label: 'Year shock ρ <span class="sub">(one year’s noise shared by the cohorts)</span>', min: 0, max: 0.8, step: 0.05, fmt: (v) => v.toFixed(2) },
    { key: 'J', label: 'Cohorts', min: 5, max: 50, step: 1, fmt: (v) => v },
    { key: 'T', label: 'Years observed', min: 3, max: 10, step: 1, fmt: (v) => v },
    { key: 'volume', label: 'Volume per year, middle cohort <span class="sub">(noise SD 1/√w per year)</span>', min: 20, max: 1000, step: 10, fmt: (v) => v },
    { key: 'spread', label: 'How unequal the volumes are', min: 0, max: 2, step: 0.25, fmt: (v) => v.toFixed(2) },
    { key: 'volNoise', label: 'Year-to-year noise in each cohort’s volume <span class="sub">(log-SD)</span>', min: 0, max: 0.8, step: 0.1, fmt: (v) => v.toFixed(1) },
  ];
  for (const s of T_SLIDERS) {
    const row = document.createElement('div'); row.className = 'row';
    const id = 'ts-' + s.key;
    row.innerHTML = `<label for="${id}">${s.label}</label><input type="range" id="${id}" min="${s.min}" max="${s.max}" step="${s.step}" value="${ts[s.key]}"><output></output>`;
    $('tl-sliders').appendChild(row);
    const inp = row.querySelector('input'), out = row.querySelector('output');
    const show = () => { out.innerHTML = s.fmt(+inp.value); };
    show();
    inp.addEventListener('input', () => { ts[s.key] = +inp.value; show(); tSchedule(); });
  }
  const tSeed = $('tl-seed');
  $('tl-draw').addEventListener('click', () => { ts.seed++; tSeed.value = ts.seed; tRenderDraw(); });
  tSeed.addEventListener('change', () => {
    const v = Math.floor(+tSeed.value);
    ts.seed = Number.isFinite(v) && v >= 0 ? v : 1; tSeed.value = ts.seed; tRenderDraw();
  });
  let tWorld = null, tData = null, tJob = 0;
  $('tl-csv').addEventListener('click', () => { if (tData) download(`credibility-lines-seed${ts.seed}.csv`, TL.toCSV(tData)); });
  // Public data (PLAN-ultimates U1e): Hachemeister (1975), hosted inside data-sets.js. Amounts are dollars, not loss rates, so P formats
  // them as numbers; there is no truth, so the "True" column and the Accuracy card give way to the Decide panel.
  const DSets = window.DataSets, tr = { on: false };
  const P = (v, d) => (tr.on ? v.toFixed(d >= 2 ? 1 : 0) : pct(v, d)), S2 = (v) => (tr.on ? v.toExponential(2) : v.toFixed(2));
  const T_NAMES = { joint: 'Joint lines, shocks modelled (recommended)', indep: 'Lines by credibility, shocks ignored', common: 'Portfolio trend for every cohort', own: 'Own line only (Z = I)' };

  function tRenderDraw() {
    const { target, data } = tr.on ? { target: null, data: DSets.hachemeister() } : TL.draw(tWorld, E.rng(ts.seed));
    tData = data; hoReset('lines');
    const F = Object.fromEntries(TL.FITS.map((f) => [f, TL.fit(data, f)])), o = tr.on ? null : TL.oracle(tWorld, data), j0 = F.joint, p = tr.on ? null : tWorld.params, tp = (g) => (tr.on ? '–' : g(p));
    const sd = (L, k) => Math.sqrt(Math.max(L[k][k], 0)), cr = (L) => (L[0][0] > 0 && L[1][1] > 0 ? (L[0][1] / Math.sqrt(L[0][0] * L[1][1])).toFixed(2) : '–');
    const rows = [
      ['Portfolio level (at t̄)', tp((q) => pct(q.mA, 1)), P(j0.portfolio[0], 1), P(F.indep.portfolio[0], 1)],
      ['Portfolio trend per year', tp((q) => pct(q.mB, 2)), P(j0.portfolio[1], 2), P(F.indep.portfolio[1], 2)],
      ['Level spread τa', tp((q) => pct(q.tauA, 1)), P(sd(j0.Lam, 0), 1), P(sd(F.indep.Lam, 0), 1)],
      ['Slope spread τb', tp((q) => pct(q.tauB, 2)), P(sd(j0.Lam, 1), 2), P(sd(F.indep.Lam, 1), 2)],
      ['Level–slope correlation (damped by θ̂)', tp((q) => q.rAB.toFixed(2)), `${cr(j0.Lam)} (θ̂ = ${j0.theta.toFixed(2)})`, `${cr(F.indep.Lam)} (θ̂ = ${F.indep.theta.toFixed(2)})`],
      ['Noise σ²', tp((q) => q.sigma2.toFixed(2)), S2(j0.noise.s2), S2(F.indep.noise.s2)],
      ['Year shock ρ', tp((q) => q.rho.toFixed(2)), j0.noise.rho.toFixed(2), 'set to 0'],
    ];
    $('tl-est').innerHTML = `<p class="sub" style="margin:10px 0 4px"><b>What the fit estimates</b> (this draw, data only). ŝ² pools the cohorts’ line residuals over T − 2 degrees of freedom; ρ̂ŝ² pools same-year residual products of different cohorts, each divided by tr((I − Pᵢ)(I − Pⱼ)) (the cohorts’ hat matrices), so both are unbiased for any volumes. Λ̂ is the exposure-weighted spread of the fitted lines minus their noise, the noise shared through the shocks added back; ignoring the shocks reads them as cohorts that move alike, mostly in the slopes.</p>
      <div class="tablewrap"><table><thead><tr><th>Parameter</th><th>True</th><th>Joint fit</th><th>Shocks ignored</th></tr></thead><tbody>` +
      rows.map((r) => `<tr><td>${r[0]}</td><td>${r[1]}</td><td>${r[2]}</td><td>${r[3]}</td></tr>`).join('') +
      `</tbody></table></div><p class="sub" style="margin:4px 0 0"><span class="badge proved">proved</span> ${lean(TL.LEAN.s2Pool)}, ${lean(TL.LEAN.rhoPool)}; Λ̂ unbiased for any noise covariance between cohorts and any volumes: ${lean(TL.LEAN.spread)}, ${lean(TL.LEAN.lambda)}. The damping θ̂ = max(0, 1 − V̂/r̂²) is the plug-in of ${lean(TL.LEAN.damping)} (θ̂ = 0: level and slope credibilities separate). Standard deviations are of the PSD-projected Λ̂.</p>`;
    const W = data.w.map((r) => r[r.length - 1]), order = W.map((_, j) => j).sort((a, b) => W[a] - W[b]), J = order.length;
    const pick = tr.on ? order.map((j) => [j, `state ${j + 1}`]) : [[order[0], 'smallest'], [order[Math.floor(J / 2)], 'median'], [order[J - 1], 'largest']];
    const zt = (j) => { const A = j0.pred[j].A; return `<table class="mtab"><tbody>${[0, 1].map((k) => `<tr>${[0, 1].map((l) => `<td>${A[k][2 * j + l].toFixed(2)}</td>`).join('')}</tr>`).join('')}</tbody></table>`; };
    const fc = (f, j) => P(F[f].pred[j].forecast, 1);
    $('tl-z').innerHTML = `<p class="sub" style="margin:10px 0 4px"><b>Credibility for level and slope</b> (joint fit): the 2 × 2 weight Ẑ of each cohort on its own fitted line (rows: level, slope predicted; columns: own level, own slope read). The rest of the weight goes to the portfolio line and, with shocks, to the other cohorts’ lines (a shared bad year is subtracted). Next year’s rate is the predicted line at year T + 1, with its plug-in error bar.</p>
      <div class="tablewrap"><table><thead><tr><th>Cohort</th><th>Volume</th><th>Ẑ (own)</th><th>True next level</th><th>Joint ± error</th><th>Shocks ignored</th><th>Portfolio trend</th><th>Own line</th></tr></thead><tbody>` +
      pick.map(([j, nm]) => `<tr><td>${nm}</td><td>${W[j].toFixed(0)}</td><td>${zt(j)}</td><td>${tr.on ? '–' : P(target[j], 1)}</td><td><b>${fc('joint', j)}</b> ± ${P(Math.sqrt(j0.pred[j].mse), 1)}</td><td>${fc('indep', j)}</td><td>${fc('common', j)}</td><td>${fc('own', j)}</td></tr>`).join('') +
      `</tbody></table></div><p class="sub" style="margin:4px 0 0"><span class="badge proved">proved</span> With the true moments the joint line gives every forecast cᵀβ (here c = (1, T + 1 − t̄)) the smallest mean squared error among unbiased linear predictors, for every distribution (${lean(TL.LEAN.forecast)}), with error cᵀ M c from the same matrix (${lean(TL.LEAN.forecastMse)}). ${tr.on ? '' : `With the true moments the error for these cohorts would be ${pick.map(([j]) => P(Math.sqrt(o.pred[j].mse), 1)).join(', ')}. `}The fit’s error bar plugs in the estimates and leaves out their own noise: under Many draws it runs about 10–15% low.</p>`;
  }

  const TN = 120, TCHUNK = 10;
  function tRenderMany() {
    const my = ++tJob, acc = {};
    let done = 0;
    const step = () => {
      if (my !== tJob) return;
      const part = TL.collect(tWorld, TCHUNK, 5000 + done);
      for (const k in part) acc[k] = (acc[k] || []).concat(part[k]);
      done += TCHUNK;
      if (done < TN) { $('tl-many-sub').textContent = `Computing… ${done} of ${TN} draws`; setTimeout(step, 0); return; }
      const s = TL.summarize(acc);
      $('tl-many-sub').innerHTML = `${TN} draws from this world. Squared error of next year’s level per cohort, weighted by next year’s volume, in % above the floor: the joint best predictor with the true Λ, σ² and ρ (typical error ${pct(Math.sqrt(s.floor), 2)}). ± 2 SE of the paired difference.`;
      floorBars($('tl-chart'), ['joint', 'indep', 'common', 'own'].map((f) => ({ label: T_NAMES[f], v: 100 * (1 + s[f].excess), e: 50 * s[f].se2, kind: f === 'joint' ? 'fit' : f === 'indep' ? 'ref' : 'other' }))
        .concat([{ label: 'Floor: joint best predictor, true moments', v: 100, kind: 'floor' }]));
      $('tl-many').innerHTML = `<table><thead><tr><th>Fit (data only)</th><th>Above the floor</th><th>± 2 SE</th></tr></thead><tbody>` +
        ['joint', 'indep', 'common', 'own'].map((f) => `<tr${f === 'joint' ? ' style="font-weight:600"' : ''}><td>${T_NAMES[f]}</td><td>+${pct(s[f].excess, 1)}</td><td>${pct(s[f].se2, 1)}</td></tr>`).join('') +
        `</tbody></table><p class="sub" style="margin:4px 0 0">Mean ρ̂ ${s.rho.toFixed(3)} (true ${tWorld.rho.toFixed(2)}), mean θ̂ ${s.theta.toFixed(2)}; the joint fit’s error bar is ${pct(s.barRatio, 0)} of its actual error. In simulation: without shocks the joint fit costs at most 2–3 points against “shocks ignored”; with shocks it is the only fit near the floor. A common portfolio trend is the usual tariff practice; it loses whenever the cohorts’ slopes differ by more than their noise. A ranking in the worlds visited, not a theorem.</p>`;
    };
    setTimeout(step, 0);
  }

  let tPending = null;
  function tSchedule() { clearTimeout(tPending); tPending = setTimeout(tUpdate, 150); }
  function tUpdate() {
    if (tr.on) { tWorld = null; tRenderDraw(); return; }
    tWorld = TL.makeWorld({ J: ts.J, T: ts.T, tauB: ts.tauB, rAB: ts.rAB, rho: ts.rho, spread: ts.spread, volNoise: ts.volNoise, volume: ts.volume });
    tRenderDraw(); tRenderMany();
  }

    // Switch between the simulated world and the public data set.
    function tSetSource(src) {
      tr.on = src === 'hach';
      tJob++; clearTimeout(tPending);
      $('tl-world-card').hidden = $('tl-many-card').hidden = tr.on;
      for (const el of [$('tl-seed').parentNode, $('tl-draw')]) el.hidden = tr.on;
      $('tl-draw-sub').textContent = tr.on ? 'public data set' : 'one draw';
      $('tl-real-note').hidden = !tr.on;
      const many = $('ho-lines-many'); if (many) many.hidden = tr.on;
      if (tr.on) {
        $('tl-real-note').innerHTML = 'Source: Hachemeister (1975), bodily-injury average claim amounts in dollars, 5 US states × 12 quarters (1970 Q3 – 1973 Q2), weights = numbers of claims; see Hachemeister, “Credibility for regression models with application to trend”, in <i>Credibility: Theory and Applications</i> (Berkeley credibility proceedings, 1975), 129–163. The fit sees claims and amounts only; the data were not generated by the fitted model, there is no truth to compare with, and a “year” here is a quarter. To judge the fits, use Decide below: it refits on the quarters before each origin and scores the next quarter.';
      }
      tUpdate();
    }
    $('tl-src').addEventListener('change', () => tSetSource($('tl-src').value));
    return { start: () => { tUpdate(); holdoutPanel('lines', { a: 'joint', b: 'common', data: () => tData, world: () => tWorld, seed: () => ts.seed, fmt: (x) => (tr.on ? '$' + Math.sqrt(Math.max(x, 0)).toFixed(0) : pct(Math.sqrt(Math.max(x, 0)), 2)) }); if (tr.on) $('ho-lines-many').hidden = true; }, redraw: () => {} };
  }
  root.UILines = { init };
})(typeof window !== 'undefined' ? window : globalThis);
