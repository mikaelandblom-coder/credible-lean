// S229. Question: S50 found corrBS never worse than the thesis's full damped fit in 40 worlds. Rerun on today's engine (regime-check.js,
// 2026-12-23) the full fit is better in 5 of the 8 worlds with the thesis's own shape. Which change of corrBS's default did it, S92
// (the variance step, corrBS/1 → /2) or S167 (the MINQUE τ̂², /2 → /3), and does it hold on fresh draws?
//
// PROTOCOL (written before any run of this script)
//   Worlds: regime thesisShape (nearly equal volumes 4400, σⱼ² × 1/16 to 16), J = 8, gamma noise, ρ 0, 0.3, 0.6, 0.9 × T 5, 10: S50's 8.
//   Fits by name: thesis/1, corrBS/1, /2, /3, BLUP/3. 2000 draws per world, seed 2029 (S50: 2026; the same seed in all worlds).
//   Primary score: volume-weighted MSE in % of the best blend. PRIMARY comparison: corrBS/3 − thesis/1, paired, 2 SE.
//   Secondary: corrBS/2 − corrBS/1 (the S92 step), corrBS/3 − corrBS/2 (the S167 step), BLUP/3 − thesis/1.
//   Already seen: the rerun's thesis/1 − corrBS/3 on S50's 600 draws: −11.9 ± 8.2, −11.5 ± 5.0, −11.1 ± 7.1, −7.2 ± 4.1, −10.6 ± 5.9, −0.9, −3.1, +3.7;
//     with the old default corrBS was better in 3 and even in 5. The worlds are the same, so this confirms or refutes that result only.
//   Against "today's default loses here": corrBS/3 is not worse beyond 2 SE in at least 4 of the 8 worlds.
//   No other regime is run: S167's own 156 worlds (volume spread 1 and 2) found MINQUE worse in none, S50's rerun app and thesis regimes
//     found the full fit better in at most 1 of 32.
// Run: node studies/runs/thesis-shape-default.js [draws] [--jobs=k]
'use strict';
const L = require('./lib.js'), { E } = L, { N, jobs } = L.args({ N: 2000 }), SEED = 2029;
const IDS = ['thesis/1', 'corrBS/1', 'corrBS/2', 'corrBS/3', 'BLUP/3'], PAIRS = [['corrBS/3', 'thesis/1'], ['corrBS/2', 'corrBS/1'], ['corrBS/3', 'corrBS/2'], ['BLUP/3', 'thesis/1']];
const worlds = L.grid({ rho: [0, 0.3, 0.6, 0.9], T: [5, 10] });

function runWorld(p) {
  const world = E.makeWorld({ J: 8, ...p, ...L.regimes.thesisShape }), best = E.floorBlend(world), r = E.rng(SEED), s = { best: [] };
  for (const id of IDS) s[id] = [];
  for (let k = 0; k < N; k++) {
    const { data, levels } = E.draw(world, r);
    s.best.push(E.weightedSE(data, best.apply(data).rates, levels));
    for (const id of IDS) s[id].push(E.weightedSE(data, L.fit(id)(data).rates, levels));
  }
  const f = L.meanSE(s.best).m;
  return { name: `rho ${p.rho} T=${p.T}`, f, rel: IDS.map((id) => 100 * L.meanSE(s[id]).m / f), d: PAIRS.map(([a, b]) => L.paired(s[a], s[b])) };
}

L.study({ S: 'S229', seed: SEED }, async () => {
  const rows = await L.mapWorlds(__filename, worlds, runWorld, jobs), names = PAIRS.map((x) => x.join(' − '));
  console.log(`thesisShape, J = 8, ${N} draws per world. MSE in % of the best blend; paired differences in points ± 2 SE.`);
  console.log(['world'.padEnd(13), ...IDS, ...names.map((x) => x.padEnd(19))].join(' | '));
  for (const r of rows) console.log([r.name.padEnd(13), ...r.rel.map((x, i) => x.toFixed(0).padStart(IDS[i].length)), ...r.d.map((d) => L.pm(d, 100 / r.f).padEnd(19))].join(' | '));
  names.forEach((n, i) => { const t = L.tally(rows.map((r) => ({ d: r.d[i], f: r.f }))); console.log(`${n}: worse in ${t.worse}, better in ${t.better}, even in ${t.even} of ${t.n}; mean ${t.mean.toFixed(1)}, range ${t.min.toFixed(1)} to ${t.max.toFixed(1)}`); });
});
