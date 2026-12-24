// S231. Question: Finding 155 proves that shrinking a noise variance is safe against the cohort's own estimate iff the factor by which it
// may change that estimate is bounded; the default corrBS/3 has no such bound. Does a bound of one standard error help the rates?
//
// PROTOCOL (written 2026-12-24, NOT RUN; the owner decides whether and when. Run it in Default or lean, committed, with studies.py save.)
//   Candidate `cap`: corrBS/3 with opts.pull: σ̃ⱼ² within the factor Hⱼ = 1 + √(Aⱼ + Cⱼκ̄/σ̂⁴) of σ̂ⱼ², the relative standard error the fit
//     itself states (1 + √(2/(T − 1)) without a volume term); no bound where σ̂ⱼ² = 0. One candidate, no variant to choose among. That the
//     bound is one standard error and not two is a convention, not a theorem; changing it after the run is a new, post hoc study.
//   Baselines: corrBS/3 (today's default), `own` (corrBS/3 with the weight from each cohort's yearly terms), thesis/1, BS/1.
//   Worlds, J = 8 unless stated, 1000 draws each, seed 2031 (the same in all worlds, so worlds are dependent):
//     A (36) regime app, thesis × σⱼ spread 0, 1, 2 × ρ 0, 0.6 × T 3, 5, 10, gamma noise (S80's and S227's grid);
//     B (8)  regime thesisShape × ρ 0, 0.3, 0.6, 0.9 × T 5, 10 (S229's);
//     C (8)  claim worlds: app volume, noise a sum of claims (shrink: true) × σⱼ spread 0, 1 × ρ 0, 0.6 × T 5, 10;
//     D (4)  J = 30, app volume, σⱼ spread 1, 2 × ρ 0.6 × T 5, 10.
//   Primary score: volume-weighted MSE in % of the best blend. PRIMARY comparison: cap − corrBS/3, paired, 2 SE, per block and over all 56.
//   Secondary: cap − own, cap − thesis/1; corrBS/3 − BS/1 only for scale.
//   Expected from the theory: a gain in B and where the spread is 2; none at spread 0 (there the pool is right, so the bound can only cost).
//   Against the idea: (i) cap worse than corrBS/3 beyond 2 SE in more worlds than it is better, over all 56; or (ii) worse by more than
//     5 points of the floor in any world of A or C; or (iii) not better beyond 2 SE in at least 5 of B's 8 worlds. Then the default stays.
//   Not decided by this study: a change of the default. If cap passes, it needs fresh worlds and held-out real data first.
//   Already seen: S227 and S229 in worlds of A and B (corrBS/3 against other variance steps); an exact calculation for one cohort with known
//     τ², a fixed weight and pool and chi-square variances in fifteen worlds of A and B (Finding 155, exploration): the bound H = 1 + √(2/(T − 1))
//     cost 0.66 to 1.06 times the own estimate, the default's weight 0.36 to 2.32. Nothing of `cap` as a fit has been run beyond a test that the bound
//     holds and that the fit returns numbers (app/engine-noise.test.js).
// Run: node studies/runs/pull-cap.js [draws] [--jobs=k]
'use strict';
const L = require('./lib.js'), { E } = L, { N, jobs } = L.args({ N: 1000 }), SEED = 2031;
const OPT = { vcW: 'kappa', tau: 'minque' };
const FITS = { 'corrBS/3': L.fit('corrBS/3'), cap: (d) => E.fitVC(d, { ...OPT, pull: true }), own: (d) => E.fitVC(d, { vcW: 'own', tau: 'minque' }), 'thesis/1': L.fit('thesis/1'), 'BS/1': L.fit('BS/1') };
const IDS = Object.keys(FITS), PAIRS = [['cap', 'corrBS/3'], ['cap', 'own'], ['cap', 'thesis/1'], ['corrBS/3', 'BS/1']];
const worlds = [
  ...L.grid({ regime: ['app', 'thesis'], noiseSpread: [0, 1, 2], rho: [0, 0.6], T: [3, 5, 10] }).map((p) => ({ block: 'A', J: 8, ...p })),
  ...L.grid({ regime: ['thesisShape'], rho: [0, 0.3, 0.6, 0.9], T: [5, 10] }).map((p) => ({ block: 'B', J: 8, ...p })),
  ...L.grid({ regime: ['app'], shrink: [true], noiseSpread: [0, 1], rho: [0, 0.6], T: [5, 10] }).map((p) => ({ block: 'C', J: 8, ...p })),
  ...L.grid({ regime: ['app'], noiseSpread: [1, 2], rho: [0.6], T: [5, 10] }).map((p) => ({ block: 'D', J: 30, ...p })),
];

function runWorld({ block, regime, ...p }) {
  const world = E.makeWorld({ ...p, ...L.regimes[regime] }), best = E.floorBlend(world), r = E.rng(SEED), s = { best: [] };
  for (const id of IDS) s[id] = [];
  for (let k = 0; k < N; k++) {
    const { data, levels } = E.draw(world, r);
    s.best.push(E.weightedSE(data, best.apply(data).rates, levels));
    for (const id of IDS) s[id].push(E.weightedSE(data, FITS[id](data).rates, levels));
  }
  const f = L.meanSE(s.best).m;
  return { block, name: `${block} ${regime} J=${p.J} spread ${p.noiseSpread ?? 2} rho ${p.rho} T=${p.T}`, f, rel: IDS.map((id) => 100 * L.meanSE(s[id]).m / f), d: PAIRS.map(([a, b]) => L.paired(s[a], s[b])) };
}

L.study({ S: 'S231', seed: SEED }, async () => {
  const rows = await L.mapWorlds(__filename, worlds, runWorld, jobs);
  console.log(`${N} draws per world. MSE in % of the best blend; paired differences in points ± 2 SE.`);
  console.log(['world'.padEnd(42), ...IDS, ...PAIRS.map((x) => x.join(' − ').padEnd(19))].join(' | '));
  for (const r of rows) console.log([r.name.padEnd(42), ...r.rel.map((x, i) => x.toFixed(0).padStart(IDS[i].length)), ...r.d.map((d) => L.pm(d, 100 / r.f).padEnd(19))].join(' | '));
  for (const b of ['A', 'B', 'C', 'D', 'all']) PAIRS.forEach((x, i) => {
    const t = L.tally(rows.filter((r) => b === 'all' || r.block === b).map((r) => ({ d: r.d[i], f: r.f })));
    console.log(`${b.padEnd(3)} ${x.join(' − ')}: worse in ${t.worse}, better in ${t.better}, even in ${t.even} of ${t.n}; mean ${t.mean.toFixed(1)}, range ${t.min.toFixed(1)} to ${t.max.toFixed(1)}`);
  });
});
