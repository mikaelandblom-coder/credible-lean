// S232. Question: Findings 155, 162, 163: whether shrinking the noise variances pays depends on their spread, on the noise in their estimates and on
// τ². One weight for the whole portfolio, fitted so that the squared error of the variances is least where an error costs the rates most, is
// motivated by 163 (b), not covered by it: there the weights q and κ are given, the pool is least squares in q and the cohorts are independent.
// Does it beat the default corrBS/3 in the rates?
//
// PROTOCOL (written 2026-12-24, NOT RUN; the owner decides whether and when. Run it committed, with studies.py save.)
//   Candidate `one`: corrBS/3 fitted once for its τ̂², then again with opts.oneWeight = that τ̂² (formula in app/engine.js at opts.oneWeight): the same
//     weight ω̂ = (1 − N̂/S)⁺ on every σ̂ⱼ², the rest on the pooled σ̂². One candidate, no variant to choose among, no hand-set number.
//   Baselines: corrBS/3 (today's default), `cap` (S231's candidate, opts.pull), `own` (weights from the cohorts' yearly terms), thesis/1.
//   Worlds: settings not used in S92, S227, S229 or S231, J = 8 unless stated, 1000 draws each, seed 2032 (shared, so worlds are dependent):
//     A (24) regime app, thesis × σⱼ spread 0, 0.7, 1.5 × ρ 0.3 × T 4, 7 × J 8, 15, gamma noise;
//     B (4)  regime thesisShape × ρ 0.45 × T 4, 7 × J 8, 15;
//     C (8)  claim worlds: app volume, noise a sum of claims (shrink: true) × σⱼ spread 0, 1.5 × ρ 0.3 × T 4, 7 × J 8, 15;
//     D (4)  J = 40, app volume, σⱼ spread 0, 1.5 × ρ 0.3 × T 4, 7.
//   Primary score: volume-weighted MSE in % of the best blend. PRIMARY comparison: one − corrBS/3, paired, 2 SE, per block and over all 40.
//   Secondary: one − cap, one − own, one − thesis/1.
//   Expected: even or slightly better at spread 0 (ω̂ is often 0 there, the pool is right), better in B and at spread 1.5 and J >= 15; at J = 8 the
//     weight is itself noisy and may lose. The theory bounds the variances' error, not the rates', and its number is far above 8 cohorts' worth.
//   Against the idea: (i) worse than corrBS/3 beyond 2 SE in more worlds than better, over all 40; or (ii) worse by more than 5 points of the
//     floor in any world of A or C; or (iii) not better beyond 2 SE in at least 2 of B's 4 worlds. Then the default stays and the rule is dropped.
//   Not decided by this study: a change of the default (fresh worlds and held-out real data first).
//   Already seen: S231's results for corrBS/3, cap, own in other worlds. Nothing of `one` has been run beyond a test that the weight lies in
//     [0, 1] and that the fit returns numbers (app/engine-noise.test.js).
// Run: node studies/runs/one-weight.js [draws] [--jobs=k]
'use strict';
const L = require('./lib.js'), { E } = L, { N, jobs } = L.args({ N: 1000 }), SEED = 2032;
const OPT = { vcW: 'kappa', tau: 'minque' };
const one = (d) => E.fitVC(d, { ...OPT, oneWeight: Math.max(E.vcEstimate(d, OPT).tauRaw, 0) });
const FITS = { 'corrBS/3': L.fit('corrBS/3'), one, cap: (d) => E.fitVC(d, { ...OPT, pull: true }), own: (d) => E.fitVC(d, { vcW: 'own', tau: 'minque' }), 'thesis/1': L.fit('thesis/1') };
const IDS = Object.keys(FITS), PAIRS = [['one', 'corrBS/3'], ['one', 'cap'], ['one', 'own'], ['one', 'thesis/1']];
const worlds = [
  ...L.grid({ regime: ['app', 'thesis'], noiseSpread: [0, 0.7, 1.5], rho: [0.3], T: [4, 7], J: [8, 15] }).map((p) => ({ block: 'A', ...p })),
  ...L.grid({ regime: ['thesisShape'], rho: [0.45], T: [4, 7], J: [8, 15] }).map((p) => ({ block: 'B', ...p })),
  ...L.grid({ regime: ['app'], shrink: [true], noiseSpread: [0, 1.5], rho: [0.3], T: [4, 7], J: [8, 15] }).map((p) => ({ block: 'C', ...p })),
  ...L.grid({ regime: ['app'], noiseSpread: [0, 1.5], rho: [0.3], T: [4, 7] }).map((p) => ({ block: 'D', J: 40, ...p })),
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

L.study({ S: 'S232', seed: SEED }, async () => {
  const rows = await L.mapWorlds(__filename, worlds, runWorld, jobs);
  console.log(`${N} draws per world. MSE in % of the best blend; paired differences in points ± 2 SE.`);
  console.log(['world'.padEnd(42), ...IDS, ...PAIRS.map((x) => x.join(' − ').padEnd(19))].join(' | '));
  for (const r of rows) console.log([r.name.padEnd(42), ...r.rel.map((x, i) => x.toFixed(0).padStart(IDS[i].length)), ...r.d.map((d) => L.pm(d, 100 / r.f).padEnd(19))].join(' | '));
  for (const b of ['A', 'B', 'C', 'D', 'all']) PAIRS.forEach((x, i) => {
    const t = L.tally(rows.filter((r) => b === 'all' || r.block === b).map((r) => ({ d: r.d[i], f: r.f })));
    console.log(`${b.padEnd(3)} ${x.join(' − ')}: worse in ${t.worse}, better in ${t.better}, even in ${t.even} of ${t.n}; mean ${t.mean.toFixed(1)}, range ${t.min.toFixed(1)} to ${t.max.toFixed(1)}`);
  });
});
