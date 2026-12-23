// S228. Question: the app's fit "corrBS g/p" (Engine.fitVCGP, model vcGP) keeps the regions' own variance estimates only when their
// measured gain exceeds their price, else it pools the variances. S57 found it 1.2 points better than the corrBS of that day, on
// average over 24 worlds. Is it better, worse or no different against today's corrBS (corrBS/3)?
//
// PROTOCOL (written before any result of this script; only smoke runs of at most 3 draws were made)
//   Primary score: volume-weighted MSE of the rates against the true levels, in % of the best blend with the true parameters.
//   Primary comparison: g/p − corrBS/3 on the same draws, with 2 SE per world; then worse / better / even beyond 2 SE out of 24, and
//     the mean and range in points. Raw rates, no balance switch (as S57; S72 scored balanced rates).
//   Secondary, no verdict: always-pooled variances (corrBS/3's options with one σ̂²) − corrBS/3, and BLUP/3 − corrBS/3.
//   Worlds: S57's 24: J = 8, gamma noise, regime app / thesis × noiseSpread 0, 1, 2 × rho 0, 0.6 × T 5, 10 (thesisShape is left out,
//     as in S57). 1000 draws per world, seed 2028 in every world. No world, draw or fit is dropped; an error stops the run.
//   SE of the mean over worlds: the worlds share the seed, so they are not independent. Per T the 12 worlds are averaged draw by draw
//     and the SE is taken over draws; the two T are combined as if perfectly correlated (an upper bound).
//   Already seen: (1) a post hoc scratch check on these 24 worlds, 600 draws, seed 2026 (S57's draws): g/p − corrBS mean +3.1 points,
//     max +17.7 ± 5.1, worse beyond 2 SE in 15 of 24, better in none. It suggested the claim "g/p no longer pays", so this run is
//     a confirmation on fresh draws in the same worlds, not evidence about other worlds. (2) S57 (g/p 1.2 better, from 7.5 better to 3.3
//     worse) and S72 (balanced rates: even in 48 of 56 worlds), both on an older corrBS. (3) S227 compared variants of Wⱼ in
//     corrBS in these worlds on seeds 2026 and 2027, so this run was moved to 2028, before any run beyond the smoke runs. (4) The smoke
//     runs' output at 3 draws, seed 2027.
//   Reading, fixed now:
//     "g/p is worse" (no longer pays): mean above 0 by more than 2 SE, and worse in more worlds than better.
//     "g/p is better" (the claim is wrong): mean below 0 by more than 2 SE, and better in more worlds than worse.
//     Anything else: no clear difference; the scratch result is then not confirmed, and "worse" may not be claimed.
//     With 24 worlds at 2 SE, about one world beyond 2 SE is expected by chance alone.
//   Limits: J = 8, one gamma shape and two regimes; a ranking in the worlds visited, not a general statement.
// Fits: corrBS/3 and BLUP/3 by name. g/p has no fixed name and uses the engine's default corrBS, so every draw checks that its rates are
// exactly those of corrBS/3 or of its pooled version, and the run stops if not.
// Run: node studies/runs/gain-price-app.js [draws] [--jobs=k]
'use strict';
const L = require('./lib.js'), { E } = L, { N, jobs } = L.args({ N: 1000 }), SEED = 2028;
const FITS = {
  corr: L.fit('corrBS/3'),
  gp: E.fitVCGP,
  pooled: (d) => E.fitVC(d, { vcW: 'kappa', tau: 'minque', pooled: true }),   // corrBS/3's options, spelled out, with one σ̂²
  blup: L.fit('BLUP/3'),
};
const OTHERS = { gp: 'g/p', pooled: 'pooled', blup: 'BLUP/3' };
const worlds = L.grid({ regime: ['app', 'thesis'], noiseSpread: [0, 1, 2], rho: [0, 0.6], T: [5, 10] });

function runWorld({ regime, ...p }) {
  const world = E.makeWorld({ J: 8, ...p, ...L.regimes[regime] }), best = E.floorBlend(world), r = E.rng(SEED);
  const s = { best: [], corr: [], gp: [], pooled: [], blup: [] };
  let picksPooled = 0;
  for (let k = 0; k < N; k++) {
    const { data, levels } = E.draw(world, r), f = {};
    s.best.push(E.weightedSE(data, best.apply(data).rates, levels));
    for (const id in FITS) { f[id] = FITS[id](data); s[id].push(E.weightedSE(data, f[id].rates, levels)); }
    const twin = f.gp.branch === 'pooled' ? f.pooled : f.corr;
    if (f.gp.rates.some((x, j) => x !== twin.rates[j])) throw new Error(`g/p (${f.gp.branch}) is not built on corrBS/3: the engine's default changed`);
    picksPooled += f.gp.branch === 'pooled';
  }
  const f = L.meanSE(s.best).m, d = {};
  for (const id in OTHERS) d[id] = L.paired(s[id], s.corr);
  return { name: `${regime} spread ${p.noiseSpread} rho ${p.rho} T=${p.T}`, T: p.T, f, d, picks: 100 * picksPooled / N,
    rel: Object.fromEntries(Object.keys(FITS).map((id) => [id, 100 * L.meanSE(s[id]).m / f])),
    points: s.gp.map((x, k) => 100 * (x - s.corr[k]) / f) };   // per draw, for the SE of the mean over worlds
}

L.study({ S: 'S228', seed: SEED }, async () => {
  const rows = await L.mapWorlds(__filename, worlds, runWorld, jobs), n = (x) => x.toFixed(0).padStart(6);
  console.log(`J = 8, gamma noise, ${N} draws per world. MSE in % of the best blend; differences to corrBS/3 in points, paired ± 2 SE.`);
  console.log('world                       | corrBS |  g/p   | pooled | BLUP/3 | g/p pools | g/p − corrBS   | pooled − corrBS | BLUP − corrBS');
  for (const r of rows) {
    const [gp, pooled, blup] = Object.keys(OTHERS).map((id) => L.pm(r.d[id], 100 / r.f));
    console.log(`${r.name.padEnd(27)} | ${['corr', 'gp', 'pooled', 'blup'].map((id) => n(r.rel[id])).join(' | ')} | ${n(r.picks)}%   | ${gp.padEnd(14)} | ${pooled.padEnd(15)} | ${blup}`);
  }
  console.log('\nSummary (beyond 2 SE, paired):');
  const t = {};
  for (const id in OTHERS) {
    const x = t[id] = L.tally(rows.map((r) => ({ d: r.d[id], f: r.f })));
    console.log(`  ${`${OTHERS[id]} − corrBS/3:`.padEnd(20)} worse in ${x.worse}, better in ${x.better}, even in ${x.even} of ${x.n}; mean ${x.mean.toFixed(1)}, range ${x.min.toFixed(1)} to ${x.max.toFixed(1)} points`);
  }
  const se = L.sum([5, 10].map((T) => { const g = rows.filter((r) => r.T === T); return L.meanSE(L.range(N).map((k) => L.sum(g.map((r) => r.points[k])) / g.length)).se; })) / 2;
  const m = t.gp.mean, says = m > 2 * se && t.gp.worse > t.gp.better ? 'g/p is worse than corrBS/3' : m < -2 * se && t.gp.better > t.gp.worse ? 'g/p is better than corrBS/3' : 'no clear difference';
  console.log(`\nPrimary: g/p − corrBS/3, mean over the ${rows.length} worlds ${m.toFixed(1)} ± ${(2 * se).toFixed(1)} points (2 SE, upper bound). By the protocol's reading: ${says}.`);
});
