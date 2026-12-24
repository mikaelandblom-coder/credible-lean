// S234. Question: Findings 170 and 171 give two limits with a guarantee for any fit and any claims law: `budget` scales all adjustments of a fit so that their weighted
// squares stay within the sum of the cohorts' own noise estimates (total error at most four times own experience's on average); `cap2` moves no cohort more than two of
// its own standard errors (each cohort within nine times its own experience's error). What do they cost today's default in ordinary portfolios, and what are they worth when one
// small cohort lies far out?
//
// PROTOCOL (written 2026-12-24, NOT RUN; the owner decides whether and when. Run it committed, with studies.py save.)
//   Candidates (two): `budget` and `cap2`, both applied to the rates of corrBS/3, with sⱼ = the cohort's own unshrunk variance estimate Σₜ wⱼₜ(xⱼₜ − x̄ⱼ)²/(T − 1).
//     (With correlated years or volumes that are not proportional to the inverse variance sⱼ is biased, and the theorem's budget condition can fail: that is part of the test.)
//   Baseline: corrBS/3 (today's default).
//   Worlds: 1000 draws each, seed 2034 (shared, so worlds are dependent), app volume, σⱼ equal, T = 5, gamma noise with shape 4 (skewness 1 a year) and 0.25 (skewness 4):
//     O (48) ordinary: shape 2 × volume spread 1, 2 × τ 0, the app's default, twice it × ρ 0, 0.3 × J 8, 20;
//     F (32) the same portfolios at the default τ, the smallest cohort's level moved up by d = 4, 7 of its own standard errors: shape 2 × spread 1, 2 × ρ 0, 0.3 × J 8, 20 × d.
//   Primary score: volume-weighted squared error in % of own experience's (z = 1). PRIMARY comparisons: budget − corrBS/3 and cap2 − corrBS/3, paired, 2 SE, per block.
//   Secondary: cap2 − budget; the worst single cohort's mean error in units of its own experience's (one number per world and fit, the largest of J means, so biased up alike for all fits).
//   Expected: `budget` costs under 2 points in O and wins in F with spread 2; `cap2` costs more in O (most at τ = 0 with shape 0.25) and wins more for the worst cohort in F.
//   Against the idea, separately for each candidate: (i) in O worse than corrBS/3 beyond 2 SE by more than 5 points in any world; or (ii) in F not better beyond 2 SE in at least
//     12 of the 16 worlds with spread 2. Then that rule is dropped. If both pass, `budget` is preferred for the total and `cap2` for single cohorts; no ranking is made between them.
//   Not decided by this study: a change of the default (fresh worlds and held-out real data first).
//   Already seen: a counterexample hunter's exploration for Finding 170 (72 worlds, gamma noise, 1000 draws, a budget of (J − 1) times the mean sⱼ): −0.6 to +1.4 points in 48 ordinary
//     worlds, −0.1 to −195 in 24 far-out ones; and for 171 (Fay–Herriot, normal noise, J = 100, c = 2): +0.85 cohorts' noise at equal levels. These worlds overlap with
//     those in kind, not in draws. This script was only tried on 2 draws, its output discarded.
// Run: node studies/runs/budget-guard.js [draws] [--jobs=k]
'use strict';
const L = require('./lib.js'), { E } = L, { N, jobs } = L.args({ N: 1000 }), SEED = 2034;
const sum = (a) => a.reduce((x, y) => x + y, 0);
const IDS = ['corrBS/3', 'budget', 'cap2'], PAIRS = [['budget', 'corrBS/3'], ['cap2', 'corrBS/3'], ['cap2', 'budget']];
const TAU = E.makeWorld({}).params.tau, base = { noiseShape: [4, 0.25], spread: [1, 2], rho: [0, 0.3], J: [8, 20], T: [5] };
const worlds = [
  ...L.grid({ ...base, tau: [0, TAU, 2 * TAU] }).map((p) => ({ block: 'O', d: 0, ...p })),
  ...L.grid({ ...base, tau: [TAU], d: [4, 7] }).map((p) => ({ block: 'F', ...p })),
];

function rules(data) {
  const W = data.w.map(sum), y = data.X.map((row, j) => sum(row.map((v, t) => v * data.w[j][t])) / W[j]);
  const s = data.X.map((row, j) => sum(row.map((v, t) => data.w[j][t] * (v - y[j]) ** 2)) / (row.length - 1));
  const r = L.fit('corrBS/3')(data).rates, G = sum(r.map((v, j) => W[j] * (v - y[j]) ** 2)), g = Math.min(1, Math.sqrt(sum(s) / G) || 1);
  const cap = (v, j) => { const a = 2 * Math.sqrt(s[j] / W[j]); return Math.max(y[j] - a, Math.min(y[j] + a, v)); };
  return { y, 'corrBS/3': r, budget: r.map((v, j) => y[j] + g * (v - y[j])), cap2: r.map(cap) };
}

function runWorld({ block, d, ...p }) {
  const world = E.makeWorld({ ...L.regimes.app, ...p }), r = E.rng(SEED), s = { own: [] }, one = { own: Array(p.J).fill(0) };
  const shift = d * Math.sqrt(world.truth.sigmaj2[0] / sum(world.w[0]));   // cohort 0 has the smallest volume
  for (const id of IDS) { s[id] = []; one[id] = Array(p.J).fill(0); }
  for (let k = 0; k < N; k++) {
    const x = E.draw(world, r), levels = x.levels.map((m, j) => (j ? m : m + shift));
    const data = { w: x.data.w, X: x.data.X.map((row, j) => (j ? row : row.map((v) => v + shift))) }, all = rules(data);
    for (const [id, rates] of [['own', all.y], ...IDS.map((i) => [i, all[i]])]) {
      s[id].push(E.weightedSE(data, rates, levels));
      rates.forEach((v, j) => { one[id][j] += (v - levels[j]) ** 2 / N; });
    }
  }
  const f = L.meanSE(s.own).m;
  return { block, name: `${block} shape ${p.noiseShape} J=${p.J} spread ${p.spread} tau ${p.tau} rho ${p.rho} d=${d}`, spread: p.spread, f, rel: IDS.map((id) => 100 * L.meanSE(s[id]).m / f),
    worst: IDS.map((id) => Math.max(...one[id].map((v, j) => v / one.own[j]))), d: PAIRS.map(([a, b]) => L.paired(s[a], s[b])) };
}

L.study({ S: 'S234', seed: SEED }, async () => {
  const rows = await L.mapWorlds(__filename, worlds, runWorld, jobs);
  console.log(`${N} draws per world. Error in % of own experience's; paired differences in points ± 2 SE; worst cohort's error in units of its own experience's.`);
  console.log(['world'.padEnd(50), ...IDS, ...PAIRS.map((x) => x.join(' − ').padEnd(19)), ...IDS.map((i) => `worst ${i}`)].join(' | '));
  for (const r of rows) console.log([r.name.padEnd(50), ...r.rel.map((x, i) => x.toFixed(0).padStart(IDS[i].length)), ...r.d.map((d) => L.pm(d, 100 / r.f).padEnd(19)), ...r.worst.map((x) => x.toFixed(2))].join(' | '));
  const groups = { O: (r) => r.block === 'O', F: (r) => r.block === 'F', 'F, spread 2': (r) => r.block === 'F' && r.spread === 2 };
  for (const b in groups) PAIRS.forEach((x, i) => {
    const t = L.tally(rows.filter(groups[b]).map((r) => ({ d: r.d[i], f: r.f })));
    console.log(`${b.padEnd(11)} ${x.join(' − ')}: worse in ${t.worse}, better in ${t.better}, even in ${t.even} of ${t.n}; mean ${t.mean.toFixed(1)}, range ${t.min.toFixed(1)} to ${t.max.toFixed(1)}`);
  });
});
