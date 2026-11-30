// S100. Purpose: the Fay–Herriot moment τ̂² as a corrBS option (PLAN Pending, "Gain against price"; literature §10o,
// Datta–Lahiri 2000). corrBS's τ̂² is thesis eq. (39) on the common-ρ table Σ̂, an exposure-weighted ANOVA-type
// equation; the candidate solves the precision-weighted equation rᵀ(Σ̂ + τ²I)⁻¹r = J − 1 (Engine fhTau,
// fitVC(data, { tau: 'fh' })), distribution-free, exact in expectation with the true Σ. Expected: a gain with
// spread volumes (REML-like), none balanced.
// Worlds: regime app / thesis, ρ ∈ {0, 0.3, 0.6}, σⱼ spread 0 or 2, volume spread 1 or 2, T ∈ {5, 10}; J = 8,
// gamma noise. Common random numbers. Scored without balancing: exposure-weighted MSE of the rates in % of the
// blend floor (true K); paired differences ± 2 SE; τ̂²/τ² mean (bias) and the share of draws with τ̂² = 0.
// Run: node studies/runs/fh-tau.js [draws] [--jobs=k]
'use strict';
const E = require('../../app/engine.js');
const L = require('./lib.js');
const { N, jobs } = L.args({ N: 600 });

const worlds = L.grid({ regime: ['app', 'thesis'], rho: [0, 0.3, 0.6], noiseSpread: [0, 2], spread: [1, 2], T: [5, 10] });
const IDS = ['vc', 'vcFH', 'blup', 'blupFH'];

function runWorld(p) {
  const world = E.makeWorld(Object.assign({ rho: p.rho, T: p.T, noiseSpread: p.noiseSpread }, L.regimes[p.regime], { spread: p.spread }));
  const fl = E.floorBlend(world), r = E.rng(2026), F = [], t2 = world.truth.tau2;
  const S = Object.fromEntries(IDS.map((k) => [k, []])), tau = { vc: [], fh: [] }, zero = { vc: 0, fh: 0 };
  for (let k = 0; k < N; k++) {
    const { levels, data } = E.draw(world, r);
    const se = (x) => E.weightedSE(data, x, levels);
    F.push(se(fl.apply(data).rates));
    const vc = E.fitVC(data), vcFH = E.fitVC(data, { tau: 'fh' });
    const fits = { vc, vcFH, blup: E.fitBLUP(data), blupFH: E.fitBLUP(data, { tau: 'fh' }) };
    for (const id of IDS) S[id].push(se(fits[id].rates));
    tau.vc.push(vc.tau2 / t2); tau.fh.push(vcFH.tau2 / t2);
    if (!(vc.tau2 > 0)) zero.vc++;
    if (!(vcFH.tau2 > 0)) zero.fh++;
  }
  const f = L.meanSE(F).m;
  return {
    p, f, zr: [Math.min(...fl.z), Math.max(...fl.z)],
    rel: Object.fromEntries(IDS.map((id) => [id, L.meanSE(S[id]).m / f])),
    d: { vc: L.paired(S.vcFH, S.vc), blup: L.paired(S.blupFH, S.blup) },
    tau: { vc: L.meanSE(tau.vc).m, fh: L.meanSE(tau.fh).m }, zero: { vc: zero.vc / N, fh: zero.fh / N },
  };
}

L.mapWorlds(__filename, worlds, runWorld, jobs).then((rows) => {
  console.log(`J = 8, gamma noise, ${N} draws per world, no balancing. MSE in % of the blend floor; Δ = FH − eq. (39), paired ± 2 SE`);
  console.log('(negative = FH better). τ̂²/τ²: mean ratio (truncated at 0); τ̂² = 0: share of draws.');
  console.log('world                               | z range   | corrBS | FH  | BLUP | FH  | Δ corrBS      | Δ BLUP        | τ̂²/τ² (39)  FH | τ̂²=0 (39)  FH');
  for (const r of rows) {
    const p = r.p, rel = (id) => (100 * r.rel[id]).toFixed(0).padStart(4), pm = (d) => L.pm(d, 100 / r.f).padEnd(13);
    const name = `${p.regime} ρ=${p.rho} σⱼ×${p.noiseSpread} vol×${p.spread} T=${p.T}`;
    console.log(`${name.padEnd(35)} | ${r.zr[0].toFixed(2)}–${r.zr[1].toFixed(2)} |  ${rel('vc')}  | ${rel('vcFH')} | ${rel('blup')} | ${rel('blupFH')} | ${pm(r.d.vc)} | ${pm(r.d.blup)} |  ${r.tau.vc.toFixed(2)}  ${r.tau.fh.toFixed(2)}  |  ${(100 * r.zero.vc).toFixed(0).padStart(3)}%  ${(100 * r.zero.fh).toFixed(0).padStart(3)}%`);
  }
  const tally = (get, sel) => {
    const rs = rows.filter(sel || (() => true));
    let w = 0, b = 0;
    const pts = rs.map((r) => { const d = get(r), g = L.sig(d, 1e-9 * r.f); if (g > 0) w++; else if (g < 0) b++; return 100 * d.m / r.f; });
    return `worse in ${w}, better in ${b}, even in ${rs.length - w - b} of ${rs.length}; mean ${(L.sum(pts) / pts.length).toFixed(1)}, range ${Math.min(...pts).toFixed(1)} to ${Math.max(...pts).toFixed(1)} points of the floor`;
  };
  console.log('\nSummary (paired, FH − eq. (39)):');
  console.log(`  corrBS: ${tally((r) => r.d.vc)}`);
  console.log(`  BLUP:   ${tally((r) => r.d.blup)}`);
  for (const rho of [0, 0.3, 0.6]) console.log(`  ρ = ${rho}: BLUP ${tally((r) => r.d.blup, (r) => r.p.rho === rho)}`);
  for (const sp of [1, 2]) console.log(`  vol×${sp}: BLUP ${tally((r) => r.d.blup, (r) => r.p.spread === sp)}`);
  for (const reg of ['app', 'thesis']) console.log(`  ${reg}: BLUP ${tally((r) => r.d.blup, (r) => r.p.regime === reg)}`);
});
