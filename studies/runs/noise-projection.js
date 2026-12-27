// S250. Question (Finding 200): a fitted table of the levels that is not positive semidefinite is projected. The app uses the Frobenius norm
// (layers.js `mbs`, slices.js `blockZ`). Does projecting in units of the noise give better rates in these two modules?
//
// PROTOCOL (written 2026-12-27, before any run that compares the two; committed first; run with studies.py save).
//   Candidate `noise`: E.projectPSDNoise: R·(R⁻¹Λ̂R⁻¹)₊·R, R the square root of the noise table (layers: the pooled S; slices: each cohort's
//     S̄ⱼ, block by block). Baseline `frob`: E.projectPSD, today's. Same data, same fit otherwise. One candidate, no hand-set number.
//   What is proved or derived already (Finding 200): with KNOWN means and noise S/w, `noise` is never worse than the raw table where the raw
//     table's rates exist, summed in noise units (by hand). Nothing ranks `noise` against `frob`, the means here are estimated, and the app's
//     score is the total premium, not the sum in noise units. So the result is open.
//   Worlds. Layers (48, T years of 3 layers): J 10, 30, 100 × T 3, 5 × count shock none, band × volume spread 0, 1.5 × cvF = cvS 0.15, 0.5.
//     Slices (36, 3 × 3 blocks and one 9 × 9): development months S 12, 18, 30 × volume 30, 100, 300 × levelSd 0.08, 0.25 × noiseRho 0, 0.5.
//     All else at the module's defaults. These are the modules' own simulators; no real data. One seed (250) for all worlds, so they are not
//     independent. Layers 1000 draws, slices 500.
//   Primary score: volume-weighted squared error of the total against the true level (layers: the `matrix` rates; slices: `joint` and `cover`,
//     the sum of the nine ultimates per volume). Comparison: noise − frob, paired, 2 SE, in % of frob's mean. Secondary (reported, decides
//     nothing): for slices the same per slice in units of the true noise variance (what the hand result is about, with estimated means here);
//     the share of draws in which the two fits differ.
//   Expected: no difference at J = 100 (the table is rarely invalid); differences at small J and short histories, either sign.
//   Decision rule, per module (slices: `joint` and `cover` both): make `noise` the default only if (i) it is better beyond 2 SE in more worlds
//     than worse, (ii) it is worse beyond 2 SE by more than 2 % in no world, and (iii) the mean of the relative differences is below 0.
//     Otherwise today's default stays and `noise` remains an option. Against the idea: any of (i)-(iii) failing.
//   Already seen: the random-table numbers of Finding 200 (Frobenius worse in 199 of 6,701 tables, noise metric in none; between the two no
//     ranking). Timing of the two modules' fits. Unit tests of the projection (PSD, unchanged when already PSD, Frobenius when the noise is I).
//     No comparison of the two fits' errors in any world.
// DEVIATION (2026-12-27): the first run (noise-projection.out.txt, commit a9b145d) printed NaN for every difference: the script read `.d` of
// L.paired, which returns `.m`. Only the SEs and the shares of differing draws were seen. That line alone was changed; design and seed as above.
// Run: node studies/runs/noise-projection.js [layer draws] [--jobs=k]
'use strict';
const L = require('./lib.js'), { E } = L;
const LY = require('../../app/layers.js'), SL = require('../../app/slices.js'), DV = require('../../app/development.js');
const { N, jobs } = L.args({ N: 1000 }), SEED = 250, NS = Math.ceil(N / 2);

const worlds = [
  ...L.grid({ J: [10, 30, 100], T: [3, 5], shock: ['none', 'band'], spread: [0, 1.5], cv: [0.15, 0.5] }).map((p) => ({ module: 'layers', ...p })),
  ...L.grid({ S: [12, 18, 30], volume: [30, 100, 300], levelSd: [0.08, 0.25], noiseRho: [0, 0.5] }).map((p) => ({ module: 'slices', ...p })),
];

function runLayers({ cv, module: _, ...p }) {
  const world = LY.makeWorld({ ...p, cvF: cv, cvS: cv }), W = world.w.map(L.sum), Wall = L.sum(W), r = E.rng(SEED);
  const s = { matrix: { frob: [], noise: [] } };
  let differ = 0;
  for (let k = 0; k < N; k++) {
    const { level, data } = LY.draw(world, r), a = LY.fit(data).rates.matrix, b = LY.fit(data, { project: 'noise' }).rates.matrix;
    const err = (x) => L.sum(x.map((y, j) => W[j] * (y - level[j]) ** 2)) / Wall;
    s.matrix.frob.push(err(a)); s.matrix.noise.push(err(b));
    if (a.some((x, j) => Math.abs(x - b[j]) > 1e-9 * Math.abs(x))) differ++;
  }
  return { s, differ: differ / N };
}

function runSlices({ module: _, ...p }) {
  const world = DV.makeWorld(p), mom = SL.trueMoments(world), Wall = L.sum(world.w), r = E.rng(SEED), ids = ['joint', 'cover'];
  const s = { joint: { frob: [], noise: [] }, cover: { frob: [], noise: [] } }, u = { joint: { frob: [], noise: [] }, cover: { frob: [], noise: [] } };
  let differ = 0;
  for (let k = 0; k < NS; k++) {
    const data = DV.draw(world, r, { counts: false }), fits = { frob: SL.fit(data), noise: SL.fit(data, { project: 'noise' }) }, th = SL.theta(data, mom.m);
    let diff = false;
    for (const id of ids) {
      for (const m of ['frob', 'noise']) {
        let tot = 0, per = 0;
        fits[m].est[id].forEach((est, j) => {
          const d = est.map((x, i) => x - th[j][i]);
          tot += world.w[j] * L.sum(d) ** 2; per += world.w[j] * L.sum(d.map((x, i) => x * x / mom.sigma2[i]));
        });
        s[id][m].push(tot / Wall); u[id][m].push(per / Wall);
      }
      if (fits.frob.est[id].some((e, j) => e.some((x, i) => Math.abs(x - fits.noise.est[id][j][i]) > 1e-9 * Math.abs(x)))) diff = true;
    }
    if (diff) differ++;
  }
  return { s, u, differ: differ / NS };
}

function runWorld(p) {
  const { s, u, differ } = p.module === 'layers' ? runLayers(p) : runSlices(p);
  const compare = (t) => Object.fromEntries(Object.entries(t).map(([id, x]) => {
    const base = L.meanSE(x.frob).m, d = L.paired(x.noise, x.frob);
    return [id, { d: 100 * d.m / base, se: 100 * d.se / base }];
  }));
  return { p, differ, total: compare(s), perSlice: u ? compare(u) : null };
}

L.study({ S: 'S250', seed: SEED }, async () => {
  const rows = await L.mapWorlds(__filename, worlds, runWorld, jobs);
  console.log(`${N} draws per layers world, ${NS} per slices world. noise − frob in % of frob's error, ± 2 SE.`);
  const f = (c) => `${c.d >= 0 ? '+' : ''}${c.d.toFixed(2)} ± ${(2 * c.se).toFixed(2)}`;
  for (const r of rows) {
    const { module, ...p } = r.p;
    console.log(`${module} ${Object.entries(p).map(([k, v]) => `${k}=${v}`).join(' ')} | differ ${(100 * r.differ).toFixed(0)} %`
      + Object.entries(r.total).map(([id, c]) => ` | ${id} ${f(c)}`).join('')
      + (r.perSlice ? Object.entries(r.perSlice).map(([id, c]) => ` | per slice ${id} ${f(c)}`).join('') : ''));
  }
  const tally = (label, list) => {
    const worse = list.filter((c) => c.d > 2 * c.se), better = list.filter((c) => c.d < -2 * c.se);
    const mean = L.sum(list.map((c) => c.d)) / list.length, max = Math.max(...list.map((c) => c.d)), min = Math.min(...list.map((c) => c.d));
    console.log(`${label}: better in ${better.length}, worse in ${worse.length} (by more than 2 %: ${worse.filter((c) => c.d > 2).length}) of ${list.length}; mean ${mean.toFixed(2)} %, range ${min.toFixed(2)} to ${max.toFixed(2)} %`);
    return better.length > worse.length && !worse.some((c) => c.d > 2) && mean < 0;
  };
  const of = (module, key, id) => rows.filter((r) => r.p.module === module).map((r) => r[key][id]);
  console.log(`layers: the rule says ${tally('layers matrix', of('layers', 'total', 'matrix')) ? 'SWITCH' : 'KEEP frob'}`);
  const j = tally('slices joint', of('slices', 'total', 'joint')), c = tally('slices cover', of('slices', 'total', 'cover'));
  console.log(`slices: the rule says ${j && c ? 'SWITCH' : 'KEEP frob'}`);
  tally('secondary, per slice joint', of('slices', 'perSlice', 'joint'));
  tally('secondary, per slice cover', of('slices', 'perSlice', 'cover'));
});
