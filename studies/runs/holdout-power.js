// Held-out power (S103): can a portfolio's own history choose between two credibility fits?
// The app's Decide tool (app/holdout.js): refit both fits on the years before each origin, predict the
// next year, score the volume-weighted squared error, paired test on the yearly differences d.
//
// Per world and pair of fits, over N draws:
//  - power: share of draws in which the test (5%, two-sided) picks the truly better fit, and wrong calls;
//  - the per-year effect size δ = E d / sd d at each origin (over the draws), and the bound
//      δ ≤ √( M̄ / (c σ²_min / W) ),  M̄ = (M_A + M_B)/2,
//    M the true level MSE of each fit at that origin, W the year's volume, σ²_min the smallest noise variance
//    per unit volume and c = 1 − ρ (the year shock's share). Derivation: E d = M_A − M_B (CrossFit), Var d ≥
//    4cσ²_min/W · E D² (the year's noise, given the past), |M_A − M_B| ≤ √(E D²)·√(2(M_A + M_B)) (Cauchy–Schwarz),
//    D² = Σw(p_A − p_B)²/W. Shown where the world's noise is σ²/w per cell (regions, crossed, lines);
//  - years needed for 80% power at 5%, ≈ 7.84/δ² (one-sample t, large n): measured, and the bound's minimum.
// Run: node studies/runs/holdout-power.js [draws]
'use strict';
const E = require('../../app/engine.js'), CR = require('../../app/crossed.js'), TL = require('../../app/lines.js'), LY = require('../../app/layers.js');
const H = require('../../app/holdout.js');
const N = +(process.argv[2] || 400);
const sum = (a) => a.reduce((s, x) => s + x, 0), mean = (a) => sum(a) / a.length;
const sd = (a) => { const m = mean(a); return Math.sqrt(sum(a.map((x) => (x - m) ** 2)) / (a.length - 1)); };

const R = (p) => E.makeWorld(Object.assign({}, E.DEFAULTS, p));
const CASES = [
  { label: 'Regions, default (J 8, T 10)', ad: 'regions', world: R({}), a: 'blup', b: 'bs', noise: (w) => ({ s2: Math.min(...w.truth.sigmaj2), c: 1 - w.params.rho }) },
  { label: 'Regions, default, BLUP vs own means', ad: 'regions', world: R({}), a: 'blup', b: 'own', noise: (w) => ({ s2: Math.min(...w.truth.sigmaj2), c: 1 - w.params.rho }) },
  { label: 'Regions, ρ 0.5, BLUP vs BS', ad: 'regions', world: R({ rho: 0.5 }), a: 'blup', b: 'bs', noise: (w) => ({ s2: Math.min(...w.truth.sigmaj2), c: 1 - w.params.rho }) },
  { label: 'Regions, T 20, BLUP vs own means', ad: 'regions', world: R({ T: 20 }), a: 'blup', b: 'own', noise: (w) => ({ s2: Math.min(...w.truth.sigmaj2), c: 1 - w.params.rho }) },
  { label: 'Regions, thesis volume 4400, BLUP vs own', ad: 'regions', world: R({ volume: 4400 }), a: 'blup', b: 'own', noise: (w) => ({ s2: Math.min(...w.truth.sigmaj2), c: 1 - w.params.rho }) },
  { label: 'Table 4×3, crossed vs thesis fit', ad: 'crossed', world: CR.makeWorld(CR.DEFAULTS), a: 'crossed', b: 'thesis', noise: (w) => ({ s2: w.params.sigma ** 2, c: 1 - w.params.rho }) },
  { label: 'Layers, split vs unsplit (T 5)', ad: 'layers', world: LY.makeWorld(LY.DEFAULTS), a: 'split', b: 'unsplit', noise: null },
  { label: 'Trend lines, joint vs portfolio trend (T 6)', ad: 'lines', world: TL.makeWorld(TL.DEFAULTS), a: 'joint', b: 'common', noise: (w) => ({ s2: w.sigma2, c: 1 - w.rho }) },
  { label: 'Trend lines, T 10, ρ 0.5, joint vs shocks ignored', ad: 'lines', world: TL.makeWorld(Object.assign({}, TL.DEFAULTS, { T: 10, rho: 0.5 })), a: 'joint', b: 'indep', noise: (w) => ({ s2: w.sigma2, c: 1 - w.rho }) },
];

console.log(`Held-out power, ${N} draws per case. Burn-in 3 years (2 for Layers). Entries per case:`);
console.log('  truth: mean over origins of the true MSE gap (M_A − M_B)/M_B; test: share of draws picking A / B / none;');
console.log('  δ: per-year effect size E d / sd d (median over origins); bound: √(M̄/(cσ²/W)) at the same origin;');
console.log('  max δ/bound over origins (must be ≤ 1 up to Monte Carlo error); years for 80% power ≈ 7.84/δ², and the bound\'s minimum.\n');

for (const cs of CASES) {
  const ad = H.ADAPTERS[cs.ad], r = E.rng(20261130), burn = cs.ad === 'layers' ? 2 : 3;
  const per = {}, verdicts = { A: 0, B: 0, none: 0 };
  let gapSum = 0, mbSum = 0;
  for (let k = 0; k < N; k++) {
    const s = ad.draw(cs.world, r), c = H.compare(ad, s.data, cs.a, cs.b, { burn });
    verdicts[c.verdict]++;
    c.origins.forEach((t0, i) => {
      const tr = ad.truncate(s.data, t0), ob = ad.observed(s.data, t0), lev = s.level(t0);
      const MA = H.loss(ad.predict(cs.a, tr), lev, ob.w), MB = H.loss(ad.predict(cs.b, tr), lev, ob.w);
      const o = per[t0] || (per[t0] = { d: [], MA: [], MB: [], invW: [] });
      o.d.push(c.d[i]); o.MA.push(MA); o.MB.push(MB); o.invW.push(1 / sum(ob.w.filter((x) => x > 0)));
      gapSum += MA - MB; mbSum += MB;
    });
  }
  const nz = cs.noise ? cs.noise(cs.world) : null, rows = [];
  for (const t0 of Object.keys(per)) {
    const o = per[t0], dl = mean(o.d) / sd(o.d), Mb = (mean(o.MA) + mean(o.MB)) / 2;
    const bound = nz ? Math.sqrt(Mb / (nz.c * nz.s2 * mean(o.invW))) : NaN;
    rows.push({ t0: +t0, dl, bound });
  }
  rows.sort((x, y) => Math.abs(x.dl) - Math.abs(y.dl));
  const med = rows[Math.floor(rows.length / 2)], ratio = Math.max(...rows.map((x) => Math.abs(x.dl) / x.bound));
  const better = gapSum < 0 ? 'A' : 'B', f = (x) => (100 * x).toFixed(0) + '%';
  console.log(`${cs.label}: A = ${cs.a}, B = ${cs.b}, ${rows.length} held-out years`);
  console.log(`  truth: A − B ${(100 * gapSum / mbSum).toFixed(1)}% of B's MSE (truly better: ${better}); test picks A ${f(verdicts.A / N)}, B ${f(verdicts.B / N)}, none ${f(verdicts.none / N)}`);
  console.log(`  δ ${med.dl.toFixed(3)}${nz ? `, bound ${med.bound.toFixed(3)}, max δ/bound ${ratio.toFixed(2)}` : ' (no bound: compound-Poisson noise)'}; years for 80% power ≈ ${Math.round(7.84 / (med.dl * med.dl))}${nz ? `, at least ${Math.ceil(7.84 / (med.bound * med.bound))}` : ''}\n`);
}
