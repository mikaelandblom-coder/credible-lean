// S96. Grouping cohorts by a cut of the sorted estimates, the cut chosen on held-out years (PLAN Pending "Grouping
// cohorts", G5a; S61 showed SURE picks a cut that hurts: +2.5 to +74 against one group). Fits, all with own group
// means and one common τ̂² (group_optimal_contiguous: then optimal groups are intervals of the level order):
//   BS        one group (the reference, = Bühlmann–Straub);
//   G2-SURE   two groups, the cut of the sorted estimates with the smallest SURE (S61's rule, for comparison);
//   G-CV      one group or a cut at position c (2 ≤ c ≤ J − 2) of the sorted estimates, chosen by the
//             leave-one-year-out score: for each year s, sort and fit on the other T − 1 years, score
//             Σⱼ wⱼₛ(rateⱼ − Xⱼₛ)² (CrossFit.integral_heldOutScore: unbiased for each rule's MSE up to a common
//             price; integral_heldOutScore_sub: differences are unbiased); the chosen rule is refit on all T years;
//   G-CVp     selection-aware: one group against the whole procedure G2-SURE (its cut re-chosen inside each
//             fold), the lower leave-one-year-out score wins: two candidates, so little selection optimism;
//   G2-true   reference, not a fit: the SURE cut of the TRUE level order (separates sorting from cutting).
// Errors are against the true levels (simulation), so the selection's optimism (integral_min_score_le) does not
// enter them: no outer fold is needed here; on real data it would be.
// Worlds: S61's (engine world, ρ = 0, regimes app / thesis, J 8 / 20, T 3 / 5 / 10, a level trend in volume β·τ)
// and cluster worlds (half the cohorts, drawn at random per data set, shifted by +δ, the rest by −δ, δ = κτ).
// Run: node studies/runs/group-crossfit.js [draws] [--jobs=k]
'use strict';
const E = require('../../app/engine.js');
const L = require('./lib.js');
const { N, jobs } = L.args({ N: 400 });
const { sum } = L;

function qnorm(p) {
  const erf = (x) => { const t = 1 / (1 + 0.3275911 * Math.abs(x)); const y = 1 - (((((1.061405429 * t - 1.453152027) * t) + 1.421413741) * t - 0.284496736) * t + 0.254829592) * t * Math.exp(-x * x); return x >= 0 ? y : -y; };
  let lo = -8, hi = 8; for (let i = 0; i < 80; i++) { const m = (lo + hi) / 2; if (0.5 * (1 + erf(m / Math.SQRT2)) < p) lo = m; else hi = m; } return (lo + hi) / 2;
}
function stats(data) {
  const J = data.X.length, T = data.X[0].length, { wt, m } = E.cohortMeans(data);
  const s2 = sum(m.map((mj, j) => sum(data.X[j].map((x, t) => data.w[j][t] * (x - mj) ** 2)) / (T - 1))) / J;
  return { J, wt, m, s2, D: wt.map((w) => s2 / w) };
}
// Groups (index arrays), one common τ̂² (pooled within-group eq. (13)), own means b ∝ ẑ (as obp-mean.js, S61).
function fitGroups(st, groups) {
  const { wt, m, s2, D, J } = st;
  let num = 0, den = 0;
  for (const g of groups) {
    const W = sum(g.map((j) => wt[j])), mw = sum(g.map((j) => wt[j] * m[j])) / W;
    num += sum(g.map((j) => wt[j] * (m[j] - mw) ** 2)); den += W - sum(g.map((j) => wt[j] ** 2)) / W;
  }
  const tau2 = Math.max(0, (num - (J - groups.length) * s2) / den);
  const z = wt.map((w) => (tau2 > 0 ? w / (w + s2 / tau2) : 0)), h = Array(J), A = Array(J);
  for (const g of groups) {
    const zs = sum(g.map((j) => z[j])), W = sum(g.map((j) => wt[j])), b = {};
    for (const j of g) b[j] = zs > 0 ? z[j] / zs : wt[j] / W;
    const mu = sum(g.map((j) => b[j] * m[j]));
    for (const j of g) { h[j] = z[j] * m[j] + (1 - z[j]) * mu; A[j] = z[j] + (1 - z[j]) * b[j]; }
  }
  const sure = sum(h.map((x, j) => wt[j] * ((x - m[j]) ** 2 - D[j] + 2 * A[j] * D[j]))) / sum(wt);
  return { rates: h, sure };
}
const sortedBy = (v) => v.map((_, j) => j).sort((a, b) => v[a] - v[b]);
/** Rule c: 0 = one group; c ≥ 2 = cut the sorted estimates after position c. */
function fitRule(data, c) {
  const st = stats(data), o = sortedBy(st.m);
  return fitGroups(st, c === 0 ? [o] : [o.slice(0, c), o.slice(c)]);
}
function sureCut(st, order) {
  let best = null;
  for (let c = 2; c <= st.J - 2; c++) { const f = fitGroups(st, [order.slice(0, c), order.slice(c)]); if (!best || f.sure < best.sure) best = f; }
  return best;
}
function cvChoice(data) {
  const J = data.X.length, T = data.X[0].length, rules = [0];
  for (let c = 2; c <= J - 2; c++) rules.push(c);
  const score = rules.map(() => 0);
  for (let s = 0; s < T; s++) {
    const sub = { w: data.w.map((r) => r.filter((_, t) => t !== s)), X: data.X.map((r) => r.filter((_, t) => t !== s)) };
    rules.forEach((c, k) => { const h = fitRule(sub, c).rates; for (let j = 0; j < J; j++) score[k] += data.w[j][s] * (h[j] - data.X[j][s]) ** 2; });
  }
  let k = 0; score.forEach((x, i) => { if (x < score[k]) k = i; });
  return { c: rules[k], rates: fitRule(data, rules[k]).rates };
}

function g2sure(data) { const st = stats(data); return sureCut(st, sortedBy(st.m)).rates; }
function cvProc(data) {
  const J = data.X.length, T = data.X[0].length, procs = [(d) => fitRule(d, 0).rates, g2sure], score = [0, 0];
  for (let s = 0; s < T; s++) {
    const sub = { w: data.w.map((r) => r.filter((_, t) => t !== s)), X: data.X.map((r) => r.filter((_, t) => t !== s)) };
    procs.forEach((f, k) => { const h = f(sub); for (let j = 0; j < J; j++) score[k] += data.w[j][s] * (h[j] - data.X[j][s]) ** 2; });
  }
  return { split: score[1] < score[0], rates: procs[score[1] < score[0] ? 1 : 0](data) };
}

const worlds = L.grid({ kind: ['trend'], regime: ['app', 'thesis'], J: [8, 20], T: [3, 5, 10], s: [0, 1, 2] })
  .concat(L.grid({ kind: ['cluster'], regime: ['app', 'thesis'], J: [8, 20], T: [3, 5, 10], s: [1, 2, 3] }));

function run(c) {
  const world = E.makeWorld(Object.assign({ J: c.J, T: c.T }, L.regimes[c.regime]));
  const { w, truth } = world, J = c.J, tau = Math.sqrt(truth.tau2), u = w.map(sum);
  const order = u.map((_, j) => j).sort((a, b) => u[a] - u[b]), rank = Array(J);
  order.forEach((j, r) => { rank[j] = r; });
  const trend = rank.map((r) => (c.kind === 'trend' ? -c.s * tau * qnorm((r + 0.5) / J) : 0));
  const r = E.rng(4000 + 31 * J + 7 * c.T + c.s), Ls = { BS: [], 'G2-SURE': [], 'G-CV': [], 'G-CVp': [], 'G2-true': [] };
  let split = 0, splitP = 0;
  for (let n = 0; n < N; n++) {
    const d = E.draw(world, r);
    let off = trend;
    if (c.kind === 'cluster') { const perm = sortedBy(Array.from({ length: J }, () => r())); off = Array(J); perm.forEach((j, k) => { off[j] = (k < J / 2 ? 1 : -1) * c.s * tau; }); }
    const levels = d.levels.map((x, j) => x + off[j]);
    const data = { w: d.data.w, X: d.data.X.map((row, j) => row.map((x) => x + off[j])) };
    const loss = (h) => sum(h.map((x, j) => u[j] * (x - levels[j]) ** 2)) / sum(u);
    const st = stats(data);
    Ls.BS.push(loss(fitRule(data, 0).rates));
    Ls['G2-SURE'].push(loss(sureCut(st, sortedBy(st.m)).rates));
    const cv = cvChoice(data); if (cv.c) split++;
    Ls['G-CV'].push(loss(cv.rates));
    const cp = cvProc(data); if (cp.split) splitP++;
    Ls['G-CVp'].push(loss(cp.rates));
    Ls['G2-true'].push(loss(sureCut(st, sortedBy(levels)).rates));
  }
  const mBS = sum(Ls.BS) / N, out = { c, split: split / N, splitP: splitP / N };
  for (const f of ['G2-SURE', 'G-CV', 'G-CVp', 'G2-true']) { const d = L.paired(Ls[f], Ls.BS); out[f] = { m: 100 * d.m / mBS, se: 100 * d.se / mBS }; }
  return out;
}

L.mapWorlds(__filename, worlds, run, jobs, (c) => c.J * c.T * c.T).then((rows) => {
  console.log(`${N} draws per world; gamma levels and noise, ρ = 0, τ = 0.10, σ = 6. Paired difference to BS (one group) in % of BS's mean loss, ± 2 SE; negative = better.`);
  console.log('trend worlds: s = β (level trend in volume, β·τ per SD of rank); cluster worlds: s = κ (two halves at ±κτ).');
  console.log('kind     regime  J  T  s |    G2-SURE        G-CV        G-CVp      G2-true  | split: CV  CVp');
  for (const x of rows) {
    const c = x.c, pm = (d) => `${d.m >= 0 ? '+' : ''}${d.m.toFixed(1)} ± ${(2 * d.se).toFixed(1)}`;
    console.log(`${c.kind.padEnd(8)} ${c.regime.padEnd(6)} ${String(c.J).padStart(2)} ${String(c.T).padStart(2)} ${c.s} | ${pm(x['G2-SURE']).padStart(12)} ${pm(x['G-CV']).padStart(12)} ${pm(x['G-CVp']).padStart(12)} ${pm(x['G2-true']).padStart(12)} | ${(100 * x.split).toFixed(0).padStart(5)}% ${(100 * x.splitP).toFixed(0).padStart(4)}%`);
  }
  const sig = (d) => (d.m - 2 * d.se > 0 ? 1 : d.m + 2 * d.se < 0 ? -1 : 0);
  for (const [name, f] of [['no structure (trend s = 0)', (x) => x.c.kind === 'trend' && x.c.s === 0], ['trend s ≥ 1', (x) => x.c.kind === 'trend' && x.c.s > 0], ['clusters', (x) => x.c.kind === 'cluster'], ['T = 3', (x) => x.c.T === 3]]) {
    const g = rows.filter(f);
    const line = (k) => { const d = g.map((x) => x[k]); return `${k} worse ${d.filter((x) => sig(x) > 0).length}, better ${d.filter((x) => sig(x) < 0).length}, mean ${(sum(d.map((x) => x.m)) / g.length).toFixed(1)}, range ${Math.min(...d.map((x) => x.m)).toFixed(1)} to ${Math.max(...d.map((x) => x.m)).toFixed(1)}`; };
    console.log(`${name} (${g.length} worlds): ${line('G-CV')}; ${line('G-CVp')}; G2-SURE mean ${(sum(g.map((x) => x['G2-SURE'].m)) / g.length).toFixed(1)}; G2-true mean ${(sum(g.map((x) => x['G2-true'].m)) / g.length).toFixed(1)}`);
  }
});
