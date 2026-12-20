// S-thin. Choosing the cohort cut by Poisson data thinning (PLAN Parked "Choosing cohorts from data by data thinning";
// literature §10cc: Neufeld et al. 2024, Dharamshi et al. 2025), against S96's held-out-year choice and one group.
// UNDER POISSON NOISE (counts N_jt ~ Poisson(w'_jt · μ_j · g_t); the core is distribution-free, this is not).
// Same 72 worlds as S96 (trend / cluster levels, app / thesis regime, J, T), with the exposure w' = w/σ² = w/36 so a
// cell's rate X = N/w' has the variance σ²/w of S96 (same credibility z); gamma levels as in S96.
// Thinning: N1 ~ Bin(N, ε) (fold 1, exposure ε·w'), N2 = N − N1 (fold 2, exposure (1−ε)·w'); N1, N2 independent given λ.
//   Thin-F2     the cut c* = SURE-minimising cut of the sorted FOLD-1 means; on fold 2 (independent of c*) the fit with
//               groups (c*) against one group, lower fold-2 SURE wins; blend fitted on fold 2 only.
//   Thin-full   same decision, the chosen groups refitted on all counts (valid: the decision used only the two folds).
//   Thin-alw    always split at c*, fitted on fold 2 (no decision: shows what the fold-1 cut alone is worth).
//   G-CV, G-CVp S96's held-out-year rules, recomputed on the same Poisson data (reference).
// Extra worlds "shock": calendar-year shock g_t = 1 + 0.2·(standardised gamma), common to all cells (Finding 65): the
// cells are independent only given g, so fold 2 is not independent of fold 1 marginally. J = 20, T = 5, app,
// no structure (s = 0) and clusters (κ = 2).
// Errors against the true levels (simulation). Run: node studies/runs/group-thinning.js [draws] [--jobs=k]
'use strict';
const E = require('../../app/engine.js');
const L = require('./lib.js');
const { N, jobs } = L.args({ N: 400 });
const { sum } = L;
const EPS = [0.3, 0.5, 0.7];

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


/** Fit with given groups (index arrays) on fold-2-type data. */
function thinFit(d1, d2, dFull) {
  const st1 = stats(d1), o = sortedBy(st1.m), J = st1.J;
  let bc = 0, bs = Infinity;
  for (let c = 2; c <= J - 2; c++) { const f = fitGroups(st1, [o.slice(0, c), o.slice(c)]); if (f.sure < bs) { bs = f.sure; bc = c; } }
  const groups = [o.slice(0, bc), o.slice(bc)], st2 = stats(d2);
  const f1 = fitGroups(st2, [sortedBy(st2.m)]), fs = fitGroups(st2, groups);
  const split = fs.sure < f1.sure;
  const full = fitGroups(stats(dFull), split ? groups : [sortedBy(stats(dFull).m)]);
  return { f2: split ? fs.rates : f1.rates, full: full.rates, alw: fs.rates, split };
}

const worlds = L.grid({ kind: ['trend'], regime: ['app', 'thesis'], J: [8, 20], T: [3, 5, 10], s: [0, 1, 2] })
  .concat(L.grid({ kind: ['cluster'], regime: ['app', 'thesis'], J: [8, 20], T: [3, 5, 10], s: [1, 2, 3] }))
  .concat([{ kind: 'shock', base: 'trend', regime: 'app', J: 20, T: 5, s: 0 }, { kind: 'shock', base: 'cluster', regime: 'app', J: 20, T: 5, s: 2 }]);

function binom(r, n, p) { let k = 0; for (let i = 0; i < n; i++) if (r() < p) k++; return k; }

function run(c) {
  const shock = c.kind === 'shock', kind = shock ? c.base : c.kind;
  const world = E.makeWorld(Object.assign({ J: c.J, T: c.T }, L.regimes[c.regime]));
  const { w, truth } = world, J = c.J, T = c.T, tau = Math.sqrt(truth.tau2), u = w.map(sum);
  const wp = w.map((row) => row.map((x) => x / 36));
  const order = u.map((_, j) => j).sort((a, b) => u[a] - u[b]), rank = Array(J);
  order.forEach((j, r) => { rank[j] = r; });
  const trend = rank.map((r) => (kind === 'trend' ? -c.s * tau * qnorm((r + 0.5) / J) : 0));
  const r = E.rng(9000 + 31 * J + 7 * T + c.s + (shock ? 500 : 0) + (kind === 'cluster' ? 100 : 0)), names = ['BS', 'G-CV', 'G-CVp'];
  for (const e of EPS) names.push(`F2@${e}`, `full@${e}`, `alw@${e}`);
  const Ls = {}; names.forEach((k) => { Ls[k] = []; });
  const splits = {}; EPS.forEach((e) => { splits[e] = 0; });
  let splitCV = 0, splitCVp = 0;
  for (let n = 0; n < N; n++) {
    const d = E.draw(world, r);
    let off = trend;
    if (kind === 'cluster') { const perm = sortedBy(Array.from({ length: J }, () => r())); off = Array(J); perm.forEach((j, k) => { off[j] = (k < J / 2 ? 1 : -1) * c.s * tau; }); }
    const levels = d.levels.map((x, j) => x + off[j]);
    const g = Array.from({ length: T }, () => (shock ? Math.max(0.2, 1 + 0.2 * r.unit(4, false)) : 1));
    const cnt = levels.map((lv, j) => wp[j].map((x, t) => r.poisson(x * lv * g[t])));
    const mk = (cm, f) => ({ w: wp.map((row) => row.map((x) => x * f)), X: cm.map((row, j) => row.map((k, t) => k / (wp[j][t] * f))) });
    const data = mk(cnt, 1);
    const loss = (h) => sum(h.map((x, j) => u[j] * (x - levels[j]) ** 2)) / sum(u);
    Ls.BS.push(loss(fitRule(data, 0).rates));
    const cv = cvChoice(data); if (cv.c) splitCV++; Ls['G-CV'].push(loss(cv.rates));
    const cp = cvProc(data); if (cp.split) splitCVp++; Ls['G-CVp'].push(loss(cp.rates));
    for (const e of EPS) {
      const c1 = cnt.map((row) => row.map((k) => binom(r, k, e))), c2 = cnt.map((row, j) => row.map((k, t) => k - c1[j][t]));
      const tf = thinFit(mk(c1, e), mk(c2, 1 - e), data);
      if (tf.split) splits[e]++;
      Ls[`F2@${e}`].push(loss(tf.f2)); Ls[`full@${e}`].push(loss(tf.full)); Ls[`alw@${e}`].push(loss(tf.alw));
    }
  }
  const mBS = sum(Ls.BS) / N, out = { c, splitCV: splitCV / N, splitCVp: splitCVp / N, splits: EPS.map((e) => splits[e] / N) };
  for (const k of names.slice(1)) { const d = L.paired(Ls[k], Ls.BS); out[k] = { m: 100 * d.m / mBS, se: 100 * d.se / mBS }; }
  return out;
}

L.mapWorlds(__filename, worlds, run, jobs, (c) => c.J * c.T * (c.regime === 'thesis' ? 9 : 1)).then((rows) => {
  const keys = ['G-CV', 'G-CVp'].concat(EPS.flatMap((e) => [`F2@${e}`, `full@${e}`, `alw@${e}`]));
  console.log(`${N} draws per world; Poisson counts (exposure w/36), gamma levels, τ = 0.10. Paired difference to BS (one group) in % of BS's mean loss, ± 2 SE; negative = better.`);
  console.log('trend worlds: s = β; cluster worlds: s = κ; shock worlds: calendar-year shock sd 0.2 on a trend (s = 0) or cluster (κ = 2) world, J = 20, T = 5, app.');
  console.log('F2 = Thin-F2 (decide on fold 2, fit fold 2), full = Thin-full, alw = Thin-alw (always split); @ε = fold-1 fraction. split% = share of draws where F2 splits.');
  const pm = (d) => `${d.m >= 0 ? '+' : ''}${d.m.toFixed(1)}±${(2 * d.se).toFixed(1)}`;
  console.log('kind    regime  J  T  s | ' + keys.map((k) => k.padStart(13)).join(' ') + ' | split% CV CVp F2@.3 .5 .7');
  for (const x of rows) {
    const c = x.c;
    console.log(`${c.kind.padEnd(7)} ${c.regime.padEnd(6)} ${String(c.J).padStart(2)} ${String(c.T).padStart(2)} ${c.s} | ${keys.map((k) => pm(x[k]).padStart(13)).join(' ')} | ${(100 * x.splitCV).toFixed(0)} ${(100 * x.splitCVp).toFixed(0)} ${x.splits.map((s) => (100 * s).toFixed(0)).join(' ')}`);
  }
  const sig = (d) => (d.m - 2 * d.se > 0 ? 1 : d.m + 2 * d.se < 0 ? -1 : 0);
  const main = rows.filter((x) => x.c.kind !== 'shock'), shk = rows.filter((x) => x.c.kind === 'shock');
  console.log(`\nWorlds where the rule beats one group (2 SE) / is worse, of ${main.length} (S96 reference: G-CV 7, G-CVp 9; the 16 = 7 + 9):`);
  for (const k of keys) console.log(`  ${k.padEnd(9)} better ${main.filter((x) => sig(x[k]) < 0).length}, worse ${main.filter((x) => sig(x[k]) > 0).length}, mean ${(sum(main.map((x) => x[k].m)) / main.length).toFixed(1)}`);
  for (const [name, f] of [['no structure (trend s = 0)', (x) => x.c.kind === 'trend' && x.c.s === 0], ['trend s ≥ 1', (x) => x.c.kind === 'trend' && x.c.s > 0], ['clusters', (x) => x.c.kind === 'cluster']]) {
    const g = main.filter(f);
    console.log(`${name} (${g.length}): ` + keys.map((k) => `${k} ${g.filter((x) => sig(x[k]) < 0).length}/${g.filter((x) => sig(x[k]) > 0).length}/${(sum(g.map((x) => x[k].m)) / g.length).toFixed(1)}`).join('; ') + '  [better/worse/mean]');
  }
  console.log(`shock worlds (${shk.length}): see rows.`);
});
