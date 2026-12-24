// S235. Question: Finding 175 proves that `k` chosen by the unbiased score with each cohort's OWN noise estimate stays within order sqrt(V * v_max) of the best `k`, any claims law; with a
// pooled estimate it can lose a fixed share of the noise when the cohorts' noise differs (Finding 167). Does this matter in portfolios like the app's, and what do the two scores cost against today's default?
//
// PROTOCOL (written 2026-12-24, NOT RUN; the owner decides whether and when. Run it committed, with studies.py save.)
//   Fits: `own` = one k for all cohorts, average volume-weighted, k minimizing sum w(rate - y)^2 - 2 sum c(1 - w/W)s_j over a grid of p = 1/(1 + k/median volume) (0, 1 and 400 values between),
//     s_j = the cohort's own unshrunk estimate sum_t w_jt(x_jt - y_j)^2/(T - 1); `pool` = the same with the mean of the s_j for every s_j.
//   Baseline: corrBS/3 (today's default).
//   Worlds: 1000 draws each, seed 2035 (shared, so worlds are dependent), app volume, gamma noise with shape 4 and 0.25 (skewness 1 and 4 a year), rho = 0 (the theorem's setting):
//     noiseSpread 0, 1 x tau 0, the app's default x J 20, 80 x both shapes, with volume spread 1, 2 at T = 5 (32 worlds) and volume spread 1 at T = 2 (16 worlds): 48 in all, 24 per noiseSpread.
//   Primary score: volume-weighted squared error in % of own experience's (z = 1). PRIMARY comparison: own - pool, paired, 2 SE, separately for noiseSpread 0 and 1.
//   Secondary: own - corrBS/3 and pool - corrBS/3.
//   Expected: own and pool within 1 point at noiseSpread 0; own better at noiseSpread 1 where tau > 0; both close to or behind corrBS/3.
//   Against the idea: with noiseSpread 1, `own` better than `pool` beyond 2 SE in fewer than half of the worlds, or worse beyond 2 SE by more than 3 points in any. Then the guarantee has no
//     visible worth in such portfolios, and that is the result.
//   Not decided by this study: a change of the default (the default also handles correlated cohorts; the score does not).
//   Already seen: the counterexample hunter's exploration for Finding 175 (normal, gamma, lognormal noise, J = 200, another code): own cheaper in most ordinary portfolios, pooled cheaper in one
//     with spread variances, normal noise and two years. These worlds overlap with those in kind, not in draws. This script was only tried on 2 draws, its output discarded.
// Run: node studies/runs/own-score.js [draws] [--jobs=k]
'use strict';
const L = require('./lib.js'), { E } = L, { N, jobs } = L.args({ N: 1000 }), SEED = 2035;
const IDS = ['corrBS/3', 'own', 'pool'], PAIRS = [['own', 'pool'], ['own', 'corrBS/3'], ['pool', 'corrBS/3']];
const TAU = E.makeWorld({}).params.tau, base = { rho: [0], noiseShape: [4, 0.25], noiseSpread: [0, 1], tau: [0, TAU], J: [20, 80] };
const worlds = [...L.grid({ ...base, spread: [1, 2], T: [5] }), ...L.grid({ ...base, spread: [1], T: [2] })];

function scored(W, y, s) {
  const tot = L.sum(W), m = L.sum(W.map((w, j) => w * y[j])) / tot, u = W.slice().sort((a, b) => a - b)[Math.floor(W.length / 2)];
  let best = Infinity, rates = y;
  for (let i = 0; i <= 401; i++) {
    const p = i / 401, c = W.map((w) => (1 - p) / (1 - p + p * w / u));
    const v = L.sum(W.map((w, j) => w * (c[j] * (y[j] - m)) ** 2 - 2 * c[j] * (1 - w / tot) * s[j]));
    if (v < best) { best = v; rates = y.map((x, j) => x - c[j] * (x - m)); }
  }
  return rates;
}

function rules(data) {
  const W = data.w.map(L.sum), y = data.X.map((row, j) => L.sum(row.map((v, t) => v * data.w[j][t])) / W[j]);
  const s = data.X.map((row, j) => L.sum(row.map((v, t) => data.w[j][t] * (v - y[j]) ** 2)) / (row.length - 1)), sbar = L.sum(s) / s.length;
  return { y, 'corrBS/3': L.fit('corrBS/3')(data).rates, own: scored(W, y, s), pool: scored(W, y, s.map(() => sbar)) };
}

function runWorld(p) {
  const world = E.makeWorld({ ...L.regimes.app, ...p }), r = E.rng(SEED), s = { y: [], 'corrBS/3': [], own: [], pool: [] };
  for (let k = 0; k < N; k++) {
    const { data, levels } = E.draw(world, r), all = rules(data);
    for (const id in s) s[id].push(E.weightedSE(data, all[id], levels));
  }
  const f = L.meanSE(s.y).m;
  return { name: `shape ${p.noiseShape} noise ${p.noiseSpread} J=${p.J} T=${p.T} spread ${p.spread} tau ${p.tau}`, noise: p.noiseSpread, f, rel: IDS.map((id) => 100 * L.meanSE(s[id]).m / f),
    d: PAIRS.map(([a, b]) => L.paired(s[a], s[b])) };
}

L.study({ S: 'S235', seed: SEED }, async () => {
  const rows = await L.mapWorlds(__filename, worlds, runWorld, jobs);
  console.log(`${N} draws per world. Error in % of own experience's; paired differences in points ± 2 SE.`);
  console.log(['world'.padEnd(48), ...IDS, ...PAIRS.map((x) => x.join(' − ').padEnd(17))].join(' | '));
  for (const r of rows) console.log([r.name.padEnd(48), ...r.rel.map((x, i) => x.toFixed(0).padStart(IDS[i].length)), ...r.d.map((d) => L.pm(d, 100 / r.f).padEnd(17))].join(' | '));
  for (const q of [0, 1]) PAIRS.forEach((x, i) => {
    const t = L.tally(rows.filter((r) => r.noise === q).map((r) => ({ d: r.d[i], f: r.f })));
    console.log(`noise spread ${q} ${x.join(' − ')}: worse in ${t.worse}, better in ${t.better}, even in ${t.even} of ${t.n}; mean ${t.mean.toFixed(1)}, range ${t.min.toFixed(1)} to ${t.max.toFixed(1)}`);
  });
});
