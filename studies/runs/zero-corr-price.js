// Where does corrBS lose to Bühlmann–Straub when the true ρ = 0 (S6, S50; Finding 57)? Finding 57: with
// equal volumes and one pooled variance the fitted ρ̂ costs only law (a)/(JT − 1). Here the 2 × 2 split of
// corrBS at ρ = 0 and equal σⱼ: variances pooled or credibility-weighted (σ̃ⱼ², the default), ρ̂ fitted
// (clipped at 0, the default) or forced to 0, with equal volumes (spread 0) and the app's volume spread;
// 'old Wⱼ' is the noise of σ̂ⱼ² from the region's own yearly terms, the default until 2026-11-29 (S89), as S50 ran.
// Entries: exposure-weighted MSE in % of the blend floor; Δ = fit − BS (± 2 SE, paired).
// Run: node studies/runs/zero-corr-price.js [draws]
'use strict';
const E = require('../../app/engine.js');
const L = require('./lib.js');
const N = +(process.argv[2] || 2000);
const noRho = (opts) => (d) => {
  const p = E.vcEstimate(d, opts);
  return E.fitVC(d, Object.assign({}, opts, { perturb: { q: -p.rhoRaw } }));
};
const FITS = {
  bs: E.fitBS,
  'pooled, ρ̂': (d) => E.fitVC(d, { pooled: true }),
  'pooled, ρ=0': noRho({ pooled: true }),
  'σ̃ⱼ, ρ̂': (d) => E.fitVC(d),
  'σ̃ⱼ, ρ=0': noRho({}),
  'old Wⱼ, ρ̂': (d) => E.fitVC(d, { vcW: 'own' }),
  'old Wⱼ,ρ=0': noRho({ vcW: 'own' }),
};
const worlds = L.grid({ regime: ['app', 'thesis'], spread: [0, 'app'], T: [5, 10] });
console.log(`J = 8, ρ = 0, equal σⱼ; draws per world: ${N}; MSE in % of the blend floor; Δ = fit − BS (± 2 SE, paired)`);
console.log('world                  | z range   | ' + Object.keys(FITS).map((k) => k.padStart(11)).join(' | '));
for (const p of worlds) {
  const par = Object.assign({ rho: 0, T: p.T, noiseSpread: 0 }, L.regimes[p.regime]);
  if (p.spread === 0) par.spread = 0;
  const world = E.makeWorld(par), fl = E.floorBlend(world), r = E.rng(2026);
  const F = [], S = Object.fromEntries(Object.keys(FITS).map((k) => [k, []]));
  for (let k = 0; k < N; k++) {
    const { levels, data } = E.draw(world, r), se = (x) => E.weightedSE(data, x, levels);
    F.push(se(fl.apply(data).rates));
    for (const [k2, fn] of Object.entries(FITS)) S[k2].push(se(fn(data).rates));
  }
  const f = L.meanSE(F).m;
  const name = `${p.regime} vol=${p.spread === 0 ? 'equal' : 'spread'} T=${p.T}`;
  const cells = Object.keys(FITS).map((k) => (k === 'bs' ? (100 * L.meanSE(S.bs).m / f).toFixed(1).padStart(11)
    : L.pm(L.paired(S[k], S.bs), 100 / f).padStart(11)));
  console.log(`${name.padEnd(22)} | ${Math.min(...fl.z).toFixed(2)}–${Math.max(...fl.z).toFixed(2)} | ${cells.join(' | ')}`);
}
