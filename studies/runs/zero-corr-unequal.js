// The app's fit at the worlds of zero-corr-unequal.py (S102): BS and the price of corrBS's pooled ρ̂ (clipped at 0,
// as the app does) against ρ̂ forced to 0, at true ρ = 0, normal cells, k cohorts R times the rest.
// Entries: BS in points of the blend floor above it; Δ (± 2 SE, paired) in points of the floor.
// Run: node studies/runs/zero-corr-unequal.js
'use strict';
const E = require('../../app/engine.js');
const L = require('./lib.js');
function run(J,k,R,T,tau,N){
  const world = E.makeWorld({ J, T, tau, rho: 0, spread: 0, growth: 0, normal: true, volume: 500 });
  world.w = world.w.map((row, j) => row.map((x) => (j < k ? x * R : x)));
  const fl = E.floorBlend(world), r = E.rng(2026), F = [], B = [], P = [], Z = [];
  const noRho = (d) => { const p = E.vcEstimate(d, { pooled: true }); return E.fitVC(d, { pooled: true, perturb: { q: -p.rhoRaw } }); };
  for (let i = 0; i < N; i++) {
    const { levels, data } = E.draw(world, r), se = (x) => E.weightedSE(data, x, levels);
    F.push(se(fl.apply(data).rates)); B.push(se(E.fitBS(data).rates));
    P.push(se(E.fitVC(data, { pooled: true }).rates)); Z.push(se(noRho(data).rates));
  }
  const f = L.meanSE(F).m;
  console.log(`J=${J} big ${k}x${R} T=${T} tau2=${tau*tau}: BS ${(100*L.meanSE(B).m/f-100).toFixed(1)} | clipped rho-hat vs rho=0: ${L.pm(L.paired(P, Z), 100 / f)}`);
}
run(8,0,1,5,0.1,8000); run(20,3,100,5,Math.sqrt(0.001),8000); run(20,3,1000,5,Math.sqrt(0.0006),8000);
