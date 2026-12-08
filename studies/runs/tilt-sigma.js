// Purpose: S149. Finding 95 (NoiseMisstated.lean): misstating the noise variance costs the rates asymmetrically, and
// which side is worse depends on z (around the plug, overstating costs more where the fitted z > 1/2). Does tilting the
// blend's σ̃ⱼ² (up for zⱼ > 1/2, down for zⱼ < 1/2) lower corrBS's rate error in the S80 worlds?
// Option opts.tilt of E.fitVC (engine.js, vcEstimate): the diagonal v = σ̃ⱼ²/wⱼ* is replaced by the v' whose z is the mean of z at
// σ̃ⱼ²e^{±eⱼ}, eⱼ = √(ζⱼWⱼ)/σ̃ⱼ², the fit's own relative sd of σⱼ² (no free number); tilt = −1 is the reversed shift (control).
// Worlds: S80's grid (regime × σⱼ spread × ρ × T, gamma noise, J = 8). Paired draws, columns in % of the floor.
// Columns: default (kappa Wⱼ), tilt, reversed tilt; their paired differences to the default (± 2 SE); share of cohorts with fitted z > 1/2;
// mean |Δz| the tilt makes.
// Run: node studies/runs/tilt-sigma.js 2000 (output tilt-sigma.out.txt; seconds) [--jobs=k]
'use strict';
const E = require('../../app/engine.js');
const L = require('./lib.js');
const { N, jobs } = L.args({ N: 600 });
const worlds = L.grid({ regime: ['app', 'thesis'], noiseSpread: [0, 1, 2], rho: [0, 0.6], T: [3, 5, 10] });

function runWorld(p) {
  const world = E.makeWorld(Object.assign({ noiseSpread: p.noiseSpread, rho: p.rho, T: p.T }, L.regimes[p.regime]));
  const fl = E.floorBlend(world), r = E.rng(2026), F = [], A = [], B = [], C = [], D = [], U = [], hi = [], dz = [];
  for (let k = 0; k < N; k++) {
    const { levels, data } = E.draw(world, r), se = (x) => E.weightedSE(data, x, levels);
    F.push(se(fl.apply(data).rates));
    const fa = E.fitVC(data), fb = E.fitVC(data, { tilt: 1 }), fc = E.fitVC(data, { tilt: -1 }), fd = E.fitVC(data, { tilt: 'down' }), fu = E.fitVC(data, { tilt: 'up' });
    D.push(se(fd.rates)); U.push(se(fu.rates));
    A.push(se(fa.rates)); B.push(se(fb.rates)); C.push(se(fc.rates));
    hi.push(fa.z.filter((x) => x > 0.5).length / fa.z.length);
    dz.push(fa.z.reduce((s, x, j) => s + Math.abs(fb.z[j] - x), 0) / fa.z.length);
  }
  const f = L.meanSE(F).m;
  return { p, a: 100 * L.meanSE(A).m / f, b: 100 * L.meanSE(B).m / f, c: 100 * L.meanSE(C).m / f, f, db: L.paired(B, A), dc: L.paired(C, A), dd: L.paired(D, A), du: L.paired(U, A), hi: L.meanSE(hi).m, dz: L.meanSE(dz).m };
}

L.mapWorlds(__filename, worlds, runWorld, jobs, (p) => p.T).then((rows) => {
  console.log(`J = 8, gamma noise, ${N} draws; MSE in % of the floor; tilt = Finding 95's direction (up where z > 1/2), rev = opposite, down / up = only the cohorts with z < ½ / z > ½; differences to the default in points (± 2 SE)`);
  console.log('world                        | default  tilt   rev | tilt − def       rev − def       | down − def      up − def         | z>½   |Δz|');
  for (const x of rows) {
    const name = `${x.p.regime} σⱼ×${x.p.noiseSpread} ρ=${x.p.rho} T=${x.p.T}`;
    console.log(`${name.padEnd(28)} | ${x.a.toFixed(0).padStart(6)} ${x.b.toFixed(0).padStart(6)} ${x.c.toFixed(0).padStart(5)} | ${L.pm(x.db, 100 / x.f).padStart(13)}  ${L.pm(x.dc, 100 / x.f).padStart(13)}  | ${L.pm(x.dd, 100 / x.f).padStart(13)}  ${L.pm(x.du, 100 / x.f).padStart(13)}  | ${x.hi.toFixed(2)}  ${x.dz.toFixed(3)}`);
  }
  for (const [key, nm] of [['db', 'tilt'], ['dc', 'rev'], ['dd', 'down only (z < ½)'], ['du', 'up only (z > ½)']]) {
    const d = rows.map((x) => 100 * x[key].m / x.f);
    console.log(`${nm} − default: mean ${(L.sum(d) / d.length).toFixed(2)}, min ${Math.min(...d).toFixed(2)}, max ${Math.max(...d).toFixed(2)} points; wins ${rows.filter((x) => L.sig(x[key], 1e-9) < 0).length}, losses ${rows.filter((x) => L.sig(x[key], 1e-9) > 0).length} of ${rows.length}`);
  }
});
