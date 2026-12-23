// S227: S80 again with every fit named, so that no engine default enters.
//
// PROTOCOL, written and committed before any run (2026-12-23).
//   Question: does the corrected Wⱼ (Finding 47, unbiased for Var σ̂ⱼ²) still give corrBS a higher rate error than the raw Wⱼ on today's engine?
//   Seen before writing it: S80's saved output (corrected − raw: mean +4.1 points, 4 wins, 19 losses of 36), and that vcw-corr.js gives
//     −0.1, 12 and 11 today. Expected reason: its "raw" column is the engine's default, which changed twice since (the volume-based Wⱼ,
//     S92, 2026-11-29; the one-step MINQUE τ̂², S167, 2026-12-13).
//   Fits, all corrBS: raw = { vcW: 'own' }, corrected = { corrW: true }, volume = { vcW: 'kappa' }; each with tau 'thesis' (eq. (39), S80's) and 'minque' (today's).
//   Worlds, seed 2026, 600 paired draws: S80's 36. Then the same with seed 2027 (fresh draws).
//   PRIMARY: corrected − raw at tau 'minque', in points of the floor: mean over worlds, wins and losses beyond 2 SE. Secondary: the same at
//     tau 'thesis' (seed 2026 should give S80's saved numbers), and corrected − volume (what vcw-corr.js compares today).
//   Against S80's conclusion ("the correction worsens the rates"): a mean ≤ 0, or no more losses than wins, on either seed.
// Run: node studies/runs/vcw-corr-named.js [draws=600] [--jobs=k]
'use strict';
const E = require('../../app/engine.js');
const L = require('./lib.js');
const { N, jobs } = L.args({ N: 600 });
const TAUS = ['thesis', 'minque'], SEEDS = [2026, 2027];
const FITS = { raw: { vcW: 'own' }, corrected: { corrW: true }, volume: { vcW: 'kappa' } };
const worlds = L.grid({ seed: SEEDS, regime: ['app', 'thesis'], noiseSpread: [0, 1, 2], rho: [0, 0.6], T: [3, 5, 10] });

function runWorld(p) {
  const world = E.makeWorld(Object.assign({ noiseSpread: p.noiseSpread, rho: p.rho, T: p.T }, L.regimes[p.regime]));
  const fl = E.floorBlend(world), r = E.rng(p.seed), F = [], S = {};
  for (let k = 0; k < N; k++) {
    const { levels, data } = E.draw(world, r), se = (x) => E.weightedSE(data, x, levels);
    F.push(se(fl.apply(data).rates));
    // MINQUE is the engine's default τ̂² and has no name of its own there: `tau` left out
    for (const tau of TAUS) for (const id in FITS) (S[`${tau} ${id}`] = S[`${tau} ${id}`] || []).push(se(E.fitVC(data, Object.assign(tau === 'thesis' ? { tau } : {}, FITS[id])).rates));
  }
  const f = L.meanSE(F).m, d = {};
  for (const tau of TAUS) { d[`${tau} c-r`] = L.paired(S[`${tau} corrected`], S[`${tau} raw`]); d[`${tau} c-v`] = L.paired(S[`${tau} corrected`], S[`${tau} volume`]); }
  return { p, f, d, m: Object.fromEntries(Object.entries(S).map(([k, x]) => [k, 100 * L.meanSE(x).m / f])) };
}

L.mapWorlds(__filename, worlds, runWorld, jobs, (p) => p.T).then((rows) => {
  console.log(`S227: corrBS by its Wⱼ (raw, corrected, volume) and τ̂² (eq. (39), one-step MINQUE); J = 8, gamma noise, ${N} paired draws; MSE in % of the floor`);
  console.log('\nsummary, points of the floor         | mean   min   max | lower  higher (beyond 2 SE) of 36');
  for (const seed of SEEDS) for (const tau of ['minque', 'thesis']) for (const [k, name] of [['c-r', 'corrected − raw   '], ['c-v', 'corrected − volume']]) {
    const x = rows.filter((q) => q.p.seed === seed), d = x.map((q) => 100 * q.d[`${tau} ${k}`].m / q.f), n = (s) => x.filter((q) => L.sig(q.d[`${tau} ${k}`], 1e-9) === s).length;
    console.log(`seed ${seed}, τ̂² ${tau.padEnd(6)}, ${name} | ${(L.sum(d) / d.length).toFixed(1).padStart(4)} ${Math.min(...d).toFixed(1).padStart(5)} ${Math.max(...d).toFixed(1).padStart(5)} | ${String(n(-1)).padStart(5)} ${String(n(1)).padStart(7)}`);
  }
  console.log('\nseed 2026                    | MINQUE: raw  corr   vol | corr − raw (± 2 SE) | eq. (39): raw  corr   vol | corr − raw (± 2 SE)');
  for (const x of rows.filter((q) => q.p.seed === 2026)) {
    const c = (tau) => Object.keys(FITS).map((id) => x.m[`${tau} ${id}`].toFixed(0).padStart(5)).join(' ');
    console.log(`${`${x.p.regime} σⱼ×${x.p.noiseSpread} ρ=${x.p.rho} T=${x.p.T}`.padEnd(28)} |      ${c('minque')} | ${L.pm(x.d['minque c-r'], 100 / x.f).padStart(19)} |        ${c('thesis')} | ${L.pm(x.d['thesis c-r'], 100 / x.f).padStart(19)}`);
  }
});
