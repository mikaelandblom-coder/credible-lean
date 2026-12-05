// S120. Purpose: Finding 72's fix (S119) says credibility on a span containing the product and the totals never loses
// to either, with the best coefficients. Can those coefficients be estimated from a portfolio's data? World: the app's
// layers world (app/layers.js), Lomax claims, gamma frequency and severity levels; with zero inflation (pi > 0) per
// policy, so the table carries Z (claim-free policies per cell). Pricers, all from the data alone:
//   totals  — BS on the total loss per unit of volume (the app's `unsplit`);
//   product — BS frequency × BS severity (`freqSev`, Findings 71–72);
//   lean    — totals + α(product − totals) [+ β·Z column], α, β by cross-fit (held-out years, stacking): app spanFit;
//   full    — 1, totals, product [, Z column], all free, the same cross-fit;
//   oracle  — the full span's coefficients regressed on the TRUE levels over a whole batch of draws (in sample: an
//             upper bound on any coefficient estimator; out of sample: fitted on one batch, scored on another).
// Error: volume-weighted squared error of the cohorts' pure premium, mean over draws, / that of the totals; paired SE.
// Run: node studies/runs/span-fitted.js
'use strict';
const L = require('../../app/layers.js');
const E = require('../../app/engine.js');

const sum = (a) => a.reduce((s, x) => s + x, 0);

// the full span by the same cross-fit as spanFit, all coefficients free
function fullSpan(data) {
  const T = data.w[0].length, sub = (A, t) => A.map((r) => r.filter((_, u) => u !== t));
  const R = L.spanRegressors(data), K = R.names.length, G = R.names.map(() => new Array(K).fill(0)), h = new Array(K).fill(0);
  for (let t = 0; t < T; t++) {
    const d = { cuts: data.cuts, w: sub(data.w, t), N: sub(data.N, t), L: sub(data.L, t) };
    if (data.Z) d.Z = sub(data.Z, t);
    L.spanRegressors(d).X.forEach((x, j) => {
      const v = data.w[j][t], y = sum(data.L[j][t]) / v;
      for (let a = 0; a < K; a++) { h[a] += v * x[a] * y; for (let b = 0; b < K; b++) G[a][b] += v * x[a] * x[b]; }
    });
  }
  const D = G.map((r, a) => Math.sqrt(r[a]) || 1), Gs = G.map((r, a) => r.map((x, b) => x / (D[a] * D[b]) + (a === b ? 1e-9 : 0)));
  const c = E.solve(Gs, h.map((x, a) => x / D[a])).map((x, a) => x / D[a]);
  return R.X.map((x) => sum(x.map((y, a) => y * c[a])));
}

function batch(world, n, seed) {
  const r = E.rng(seed), W = world.w.map(sum), Wall = sum(W), ids = ['totals', 'product', 'lean', 'full'], e = {}, rows = [];
  ids.forEach((i) => { e[i] = []; });
  const coef = [];
  for (let k = 0; k < n; k++) {
    const { level, data } = L.draw(world, r), f = L.fit(data), sp = L.spanFit(data);
    const p = { totals: f.rates.unsplit, product: f.rates.freqSev, lean: sp.rates, full: fullSpan(data) };
    for (const id of ids) e[id].push(sum(p[id].map((x, j) => W[j] * (x - level[j]) ** 2)) / Wall);
    coef.push(sp.coef);
    L.spanRegressors(data).X.forEach((x, j) => rows.push({ x, y: level[j], v: W[j] / Wall }));
  }
  return { e, rows, coef };
}

function ols(rows) {
  const K = rows[0].x.length, G = [...Array(K)].map(() => Array(K).fill(0)), h = Array(K).fill(0);
  rows.forEach(({ x, y, v }) => { for (let a = 0; a < K; a++) { h[a] += v * x[a] * y; for (let b = 0; b < K; b++) G[a][b] += v * x[a] * x[b]; } });
  return E.solve(G, h);
}
const sse = (rows, f) => sum(rows.map((q) => q.v * (f(q.x) - q.y) ** 2));
const m = (a) => sum(a) / a.length, se = (a) => Math.sqrt(Math.max(m(a.map((x) => x * x)) - m(a) ** 2, 0) / a.length);

const ZI = L.ZI_WORLD, n = 200;
const worlds = [
  ['default (Poisson, gamma levels CV 0.3, unequal volumes, J 30; no Z)', {}],
  ['zero-inflated, S119 region, severity CV 1 (α 2.5)', Object.assign({}, ZI)],
  ['zero-inflated, severity CV 2 (α 2.5)', Object.assign({}, ZI, { cvS: 2 })],
  ['zero-inflated, severity CV 4 (α 2.5)', Object.assign({}, ZI, { cvS: 4 })],
  ['zero-inflated, severity CV 4, α 2.05 (claim CV ≈ 6; S119: CV(ψ) 4, σ/m 10)', Object.assign({}, ZI, { cvS: 4, alpha: 2.05 })],
];
console.log(`Span pricer with fitted coefficients (Finding 72's fix) against the product and the totals. ${n} draws per world.`);
console.log(`Zero-inflated preset (app ZI_WORLD): ${JSON.stringify(ZI)}; T 5 years, cuts [20, 100], θ 10.`);
console.log('MSE / MSE of the totals; Δ = paired difference to the product (/ totals) ± SE; coef = mean fitted (α, β).\n');
for (const [name, q] of worlds) {
  const w = L.makeWorld(q), A = batch(w, n, 101), B = batch(w, n, 202), t = m(A.e.totals);
  const d = (id) => A.e[id].map((x, i) => x - A.e.product[i]);
  const c = ols(A.rows), tB = sse(B.rows, (x) => x[1]), tA = sse(A.rows, (x) => x[1]);
  const lin = (x) => sum(x.map((y, a) => y * c[a]));
  console.log(name);
  console.log(`  product ${(m(A.e.product) / t).toFixed(4)}  lean ${(m(A.e.lean) / t).toFixed(4)} (Δ ${(m(d('lean')) / t).toFixed(4)} ± ${(se(d('lean')) / t).toFixed(4)})`
    + `  full ${(m(A.e.full) / t).toFixed(4)} (Δ ${(m(d('full')) / t).toFixed(4)} ± ${(se(d('full')) / t).toFixed(4)})`);
  console.log(`  lean coef ${A.coef[0].map((_, i) => m(A.coef.map((x) => x[i])).toFixed(2)).join(', ')}`
    + ` (sd ${A.coef[0].map((_, i) => Math.sqrt(m(A.coef.map((x) => x[i] ** 2)) - m(A.coef.map((x) => x[i])) ** 2).toFixed(2)).join(', ')})`);
  console.log(`  oracle (${A.rows.length} cohorts): in sample product ${(sse(A.rows, (x) => x[2]) / tA).toFixed(4)}, span ${(sse(A.rows, lin) / tA).toFixed(4)};`
    + ` out of sample product ${(sse(B.rows, (x) => x[2]) / tB).toFixed(4)}, span ${(sse(B.rows, lin) / tB).toFixed(4)}; coef ${c.map((x) => x.toFixed(2)).join(', ')}\n`);
}
