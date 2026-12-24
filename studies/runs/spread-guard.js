// S233. Question: Finding 164: the default's τ̂² (one step of MINQUE) has no guarantee against own experience, Fay–Herriot's has one, and so has the
// larger of the two (its proof covers any τ̂² at or above the Fay–Herriot root, with one common σ̂² and no correlations; the fits below use a fitted table, so the theorem motivates
// but does not cover them). What does that protection cost in ordinary
// portfolios, and what is it worth when one small cohort lies far out?
//
// PROTOCOL (written 2026-12-24, NOT RUN; the owner decides whether and when. Run it committed, with studies.py save.)
//   Candidate `larger`: corrBS/3 with τ̂² = the larger of today's MINQUE value and the Fay–Herriot root on the same fitted noise table. One candidate.
//   Baselines: corrBS/3 (today's default), `fh` (corrBS/3 with the Fay–Herriot τ̂²), BS/1.
//   Worlds: 1000 draws each, seed 2033 (shared, so worlds are dependent), app volume, gamma noise, σⱼ equal:
//     O (24) ordinary: volume spread 1, 2 × τ 0, the app's default, twice it × ρ 0, 0.3 × J 8, 20, T = 5;
//     F (16) the same portfolios at the default τ, the smallest cohort's level moved up by d = 4, 7 of its own standard errors: spread 1, 2 × ρ 0, 0.3 × J 8, 20, T = 5.
//   Primary score: volume-weighted squared error in % of own experience's (z = 1). PRIMARY comparison: larger − corrBS/3, paired, 2 SE, per block.
//   Secondary: larger − fh, fh − corrBS/3.
//   Expected: `larger` loses a little in O (a larger τ̂² is biased up, most at τ = 0) and wins in F with spread 2.
//   Against the idea: (i) in O worse than corrBS/3 beyond 2 SE by more than 5 points in any world, or worse in more than half of the 24; or
//     (ii) in F not better beyond 2 SE in at least 6 of the 8 worlds with spread 2. Then the default stays and the rule is dropped.
//   Not decided by this study: a change of the default (fresh worlds and held-out real data first).
//   Already seen: a counterexample hunter's exploration for Finding 164 (normal noise, one cohort of volume 1, the rest M; tables there): fh far better than
//     corrBS/3 for J = 5, 10, worse than it for J = 50 with the cohort 5–7 standard errors out; S100: fh worse than MINQUE in 32 of 48 ordinary worlds,
//     better in 10. `larger` has not been looked at: only a test on 2 draws that the script runs, its output discarded.
// Run: node studies/runs/spread-guard.js [draws] [--jobs=k]
'use strict';
const L = require('./lib.js'), { E } = L, { N, jobs } = L.args({ N: 1000 }), SEED = 2033;
const est = (d, tau) => Math.max(E.vcEstimate(d, { vcW: 'kappa', tau }).tauRaw, 0);
const fh = (d) => E.fitVC(d, { vcW: 'kappa', tau: 'fh' });
const larger = (d) => (est(d, 'fh') > est(d, 'minque') ? fh(d) : L.fit('corrBS/3')(d));
const FITS = { 'corrBS/3': L.fit('corrBS/3'), larger, fh, 'BS/1': L.fit('BS/1') };
const IDS = Object.keys(FITS), PAIRS = [['larger', 'corrBS/3'], ['larger', 'fh'], ['fh', 'corrBS/3']];
const TAU = E.makeWorld({}).params.tau, base = { spread: [1, 2], rho: [0, 0.3], J: [8, 20], T: [5] };
const worlds = [
  ...L.grid({ ...base, tau: [0, TAU, 2 * TAU] }).map((p) => ({ block: 'O', d: 0, ...p })),
  ...L.grid({ ...base, tau: [TAU], d: [4, 7] }).map((p) => ({ block: 'F', ...p })),
];
const sum = (a) => a.reduce((x, y) => x + y, 0);

function runWorld({ block, d, ...p }) {
  const world = E.makeWorld({ ...p, ...L.regimes.app }), r = E.rng(SEED), s = { own: [] };
  const shift = d * Math.sqrt(world.truth.sigmaj2[0] / sum(world.w[0]));   // cohort 0 has the smallest volume
  for (const id of IDS) s[id] = [];
  for (let k = 0; k < N; k++) {
    const x = E.draw(world, r), levels = x.levels.map((m, j) => (j ? m : m + shift));
    const data = { w: x.data.w, X: x.data.X.map((row, j) => (j ? row : row.map((v) => v + shift))) };
    s.own.push(E.weightedSE(data, data.X.map((row, j) => sum(row.map((v, t) => v * data.w[j][t])) / sum(data.w[j])), levels));
    for (const id of IDS) s[id].push(E.weightedSE(data, FITS[id](data).rates, levels));
  }
  const f = L.meanSE(s.own).m;
  return { block, name: `${block} J=${p.J} spread ${p.spread} tau ${p.tau} rho ${p.rho} d=${d}`, spread: p.spread, f, rel: IDS.map((id) => 100 * L.meanSE(s[id]).m / f), d: PAIRS.map(([a, b]) => L.paired(s[a], s[b])) };
}

L.study({ S: 'S233', seed: SEED }, async () => {
  const rows = await L.mapWorlds(__filename, worlds, runWorld, jobs);
  console.log(`${N} draws per world. Error in % of own experience's; paired differences in points ± 2 SE.`);
  console.log(['world'.padEnd(40), ...IDS, ...PAIRS.map((x) => x.join(' − ').padEnd(19))].join(' | '));
  for (const r of rows) console.log([r.name.padEnd(40), ...r.rel.map((x, i) => x.toFixed(0).padStart(IDS[i].length)), ...r.d.map((d) => L.pm(d, 100 / r.f).padEnd(19))].join(' | '));
  const groups = { O: (r) => r.block === 'O', F: (r) => r.block === 'F', 'F, spread 2': (r) => r.block === 'F' && r.spread === 2 };
  for (const b in groups) PAIRS.forEach((x, i) => {
    const t = L.tally(rows.filter(groups[b]).map((r) => ({ d: r.d[i], f: r.f })));
    console.log(`${b.padEnd(11)} ${x.join(' − ')}: worse in ${t.worse}, better in ${t.better}, even in ${t.even} of ${t.n}; mean ${t.mean.toFixed(1)}, range ${t.min.toFixed(1)} to ${t.max.toFixed(1)}`);
  });
});
