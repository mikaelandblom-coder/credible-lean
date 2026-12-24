// S236. Question: when every year has its own shock, common to all cohorts, does it matter in portfolios like the app's that `k` is chosen with residual noise estimates (the year's average taken off first,
// Finding 182) instead of each cohort's plain spread between its years (Finding 175)? And does one constant added to the rates, so that the total stays own experience's (Finding 181), help or cost?
//
// PROTOCOL (written 2026-12-24, NOT RUN; the owner decides whether and when. Run it committed, with studies.py save.)
//   Fits: `spread` = one k for all cohorts, average volume-weighted, k minimizing sum w(rate - y)^2 - 2 sum c(1 - w/W)s_j over a grid of p = 1/(1 + k/median volume) (0, 1 and 400 values between),
//     s_j = the cohort's own unshrunk estimate sum_t w_jt(x_jt - y_j)^2/(T - 1); `resid` = the same with s_j from x_jt minus the year's volume-weighted average over the cohorts;
//     `spread+c`, `resid+c` = their rates plus one constant, so that sum w rate = sum w y.
//   Baseline: corrBS/3 (today's default).
//   Worlds: 1000 draws each, seed 2036 (shared, so worlds are dependent), app volume, volume spread 1, gamma noise with shape 4, rho = 0; a normal year shock z_t of size phi on top of the drawn table, either
//     added (x + phi z_t, the theorem's setting) or multiplying (x(1 + phi z_t)): phi 0, 0.1, 0.2 x add, times x tau 0, the app's default x J 20, 80 x T 3, 5 (phi 0 once: 8 + 32 = 40 worlds).
//   Primary score: volume-weighted squared error against the levels, in % of own experience's (z = 1). PRIMARY comparison: resid - spread, paired, 2 SE, separately for phi = 0 and phi = 0.2.
//   Secondary: resid+c - resid; resid - corrBS/3 (the default is built for a common shock, so it has the advantage where phi > 0).
//   Expected: at phi = 0 within 1 point; at phi = 0.2 resid better, most at J = 80; the constant changes little here because volumes and levels are unrelated in these worlds.
//   Against the idea: at phi = 0.2 `resid` better than `spread` beyond 2 SE in fewer than half of the worlds, or at phi = 0 worse beyond 2 SE by more than 3 points in any. Then the guarantee has no visible
//     worth in such portfolios, and that is the result.
//   Not decided by this study: a change of the default. Year volumes here are proportional but not equal (the engine's growth), which the theorem does not cover.
//   Already seen: the counterexample hunter's exploration for Findings 181 and 182 (another code, up to 1000 cohorts): the plain spread harmless for normal noise at 10 to 30 cohorts and two years, costly from 100 on.
//     This script was only checked for syntax (node --check).
// Run: node studies/runs/year-effect-score.js [draws] [--jobs=k]
'use strict';
const L = require('./lib.js'), { E } = L, { N, jobs } = L.args({ N: 1000 }), SEED = 2036;
const IDS = ['corrBS/3', 'spread', 'resid', 'spread+c', 'resid+c'], PAIRS = [['resid', 'spread'], ['resid+c', 'resid'], ['resid', 'corrBS/3']];
const TAU = E.makeWorld({}).params.tau, base = { rho: [0], noiseShape: [4], spread: [1], tau: [0, TAU], J: [20, 80], T: [3, 5] };
const worlds = [...L.grid({ ...base, phi: [0], kind: ['none'] }), ...L.grid({ ...base, phi: [0.1, 0.2], kind: ['add', 'times'] })];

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

/** Each cohort's unshrunk noise estimate from its spread between years. */
const spreadOf = (X, w) => X.map((row, j) => {
  const m = L.sum(row.map((v, t) => v * w[j][t])) / L.sum(w[j]);
  return L.sum(row.map((v, t) => w[j][t] * (v - m) ** 2)) / (row.length - 1);
});

function keepTotal(W, y, r) { const a = L.sum(W.map((w, j) => w * (y[j] - r[j]))) / L.sum(W); return r.map((x) => x + a); }

function rules(data) {
  const { X, w } = data, W = w.map(L.sum), y = X.map((row, j) => L.sum(row.map((v, t) => v * w[j][t])) / W[j]);
  const year = X[0].map((_, t) => L.sum(X.map((row, j) => w[j][t] * row[t])) / L.sum(w.map((row) => row[t])));
  const spread = scored(W, y, spreadOf(X, w)), resid = scored(W, y, spreadOf(X.map((row) => row.map((v, t) => v - year[t])), w));
  return { y, 'corrBS/3': L.fit('corrBS/3')(data).rates, spread, resid, 'spread+c': keepTotal(W, y, spread), 'resid+c': keepTotal(W, y, resid) };
}

function runWorld(q) {
  const { phi, kind, ...p } = q, world = E.makeWorld({ ...L.regimes.app, ...p }), r = E.rng(SEED), rs = E.rng(SEED + 1), s = Object.fromEntries(['y', ...IDS].map((id) => [id, []]));
  for (let k = 0; k < N; k++) {
    const { data, levels } = E.draw(world, r), z = Array.from({ length: p.T }, () => phi * rs.normal());
    const X = data.X.map((row) => row.map((v, t) => (kind === 'times' ? v * (1 + z[t]) : v + z[t]))), all = rules({ ...data, X });
    for (const id in s) s[id].push(E.weightedSE(data, all[id], levels));
  }
  const f = L.meanSE(s.y).m;
  return { name: `phi ${phi} ${kind} J=${p.J} T=${p.T} tau ${p.tau}`, phi, f, rel: IDS.map((id) => 100 * L.meanSE(s[id]).m / f), d: PAIRS.map(([a, b]) => L.paired(s[a], s[b])) };
}

L.study({ S: 'S236', seed: SEED }, async () => {
  const rows = await L.mapWorlds(__filename, worlds, runWorld, jobs);
  console.log(`${N} draws per world. Error in % of own experience's; paired differences in points ± 2 SE.`);
  console.log(['world'.padEnd(40), ...IDS, ...PAIRS.map((x) => x.join(' − ').padEnd(19))].join(' | '));
  for (const r of rows) console.log([r.name.padEnd(40), ...r.rel.map((x, i) => x.toFixed(0).padStart(IDS[i].length)), ...r.d.map((d) => L.pm(d, 100 / r.f).padEnd(19))].join(' | '));
  for (const q of [0, 0.1, 0.2]) PAIRS.forEach((x, i) => {
    const t = L.tally(rows.filter((r) => r.phi === q).map((r) => ({ d: r.d[i], f: r.f })));
    console.log(`phi ${q} ${x.join(' − ')}: worse in ${t.worse}, better in ${t.better}, even in ${t.even} of ${t.n}; mean ${t.mean.toFixed(1)}, range ${t.min.toFixed(1)} to ${t.max.toFixed(1)}`);
  });
});
