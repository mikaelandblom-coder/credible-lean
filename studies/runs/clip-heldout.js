// S95. Clip or keep ẑ, chosen on held-out years (PLAN Pending; Finding 36, S83; owner 2026-11-28: "in real life you
// don't know if the true z is in [0, 1]"). corrBS's ẑⱼ kept (the app's default), clipped to [0, 1] (thesis eq. (34),
// b and μ̂ unchanged), and chosen per data set by the leave-one-year-out score (Engine.loyoLoss on both rules, the lower
// wins; CrossFit.integral_heldOutScore: unbiased for each rule's MSE from T − 1 years, up to a price common to both).
// Worlds: the app's (J = 8, z* ≤ 1.03 everywhere, S83) and the few-region worlds where z* goes well above 1 (J = 2–4,
// small τ, strong correlation, equal volumes, σⱼ spread). Columns: true z* range; the floor's own clip cost
// g(z* − 1)² (exact, Finding 36); MSE in % of the floor for keep, clip, choose; how often choose clipped.
// Run: node studies/runs/clip-heldout.js [draws] [--jobs=k]
'use strict';
const E = require('../../app/engine.js');
const L = require('./lib.js');
const { N, jobs } = L.args({ N: 400 });
const clip = (z) => Math.max(0, Math.min(z, 1));
const clipFit = (f) => Object.assign({}, f, { rates: f.means.map((m, j) => clip(f.z[j]) * m + (1 - clip(f.z[j])) * f.mu) });
const keepFn = (d) => E.fitVC(d), clipFn = (d) => clipFit(E.fitVC(d));

const worlds = L.grid({ J: [2, 3, 4], rho: [0.6, 0.8, 0.95], tau: [0.05, 0.1], noiseSpread: [1, 2], T: [5, 10] }).map((p) => Object.assign({ spread: 0 }, p))
  .concat(L.grid({ J: [8], rho: [0, 0.6], tau: [0.1], noiseSpread: [0, 1], T: [5, 10] }).map((p) => Object.assign({ spread: 1 }, p)));

function run(p) {
  const w = E.makeWorld(p), fl = E.floorBlend(w), r = E.rng(2027), J = w.J;
  // exact clip cost of the floor itself (true K): Σⱼ wⱼ(MSE(clip z*) − MSE(z*))/w, in % of the floor
  const wt = w.w.map(L.sum), W = L.sum(wt);
  const mse = (z) => L.sum(z.map((x, j) => wt[j] * E.blendMSE(fl.K, w.truth.tau2, fl.b, fl.s2, j, x))) / W;
  const floorClip = 100 * (mse(fl.z.map(clip)) / mse(fl.z) - 1);
  const F = [], K = [], C = [], S = [];
  let clipped = 0, out = 0;
  for (let k = 0; k < N; k++) {
    const { levels, data } = E.draw(w, r), se = (x) => E.weightedSE(data, x, levels);
    const f = E.fitVC(data), fc = clipFit(f);
    if (f.z.some((z) => z > 1 || z < 0)) out++;
    const useClip = E.loyoLoss(data, clipFn) < E.loyoLoss(data, keepFn);
    if (useClip) clipped++;
    F.push(se(fl.apply(data).rates)); K.push(se(f.rates)); C.push(se(fc.rates)); S.push(useClip ? C[k] : K[k]);
  }
  const fm = L.meanSE(F).m, pc = (x) => 100 * L.meanSE(x).m / fm;
  const dC = L.paired(C, K), dS = L.paired(S, K);
  return { p, zmin: Math.min(...fl.z), zmax: Math.max(...fl.z), floorClip, keep: pc(K), clip: pc(C), choose: pc(S),
    dC: { m: 100 * dC.m / fm, se: 100 * dC.se / fm }, dS: { m: 100 * dS.m / fm, se: 100 * dS.se / fm }, clipShare: clipped / N, outShare: out / N };
}

L.mapWorlds(__filename, worlds, run, jobs, (p) => p.T).then((rows) => {
  console.log(`corrBS (gamma noise), ${N} paired draws per world. MSE in % of the floor; clip − keep and choose − keep ± 2 SE`);
  console.log('world                               z* range     floor clip | ẑ out  keep  clip  choose | clip−keep     choose−keep  | chose clip');
  for (const x of rows) {
    const p = x.p, tag = `J=${p.J} ρ=${p.rho} τ=${p.tau} σ×${p.noiseSpread} T=${p.T}`;
    const pm = (d) => `${d.m >= 0 ? '+' : ''}${d.m.toFixed(1)} ± ${(2 * d.se).toFixed(1)}`;
    console.log(`${tag.padEnd(36)}${x.zmin.toFixed(2)}–${x.zmax.toFixed(2)}${(x.zmax > 1 ? '*' : ' ')}  ${('+' + x.floorClip.toFixed(1)).padStart(7)}   | ${(100 * x.outShare).toFixed(0).padStart(4)}% ${x.keep.toFixed(0).padStart(5)} ${x.clip.toFixed(0).padStart(5)} ${x.choose.toFixed(0).padStart(6)}  | ${pm(x.dC).padStart(12)} ${pm(x.dS).padStart(13)} | ${(100 * x.clipShare).toFixed(0).padStart(5)}%`);
  }
  const sig = (d) => (d.m - 2 * d.se > 0 ? 1 : d.m + 2 * d.se < 0 ? -1 : 0);
  for (const [name, f] of [['some z* > 1.05', (x) => x.zmax > 1.05], ['every z* ≤ 1.05', (x) => x.zmax <= 1.05]]) {
    const g = rows.filter(f); if (!g.length) continue;
    const best = g.map((x) => Math.min(x.keep, x.clip));
    console.log(`\n${name}: ${g.length} worlds. clip vs keep: worse ${g.filter((x) => sig(x.dC) > 0).length}, better ${g.filter((x) => sig(x.dC) < 0).length}; mean ${(L.sum(g.map((x) => x.dC.m)) / g.length).toFixed(2)}, max ${Math.max(...g.map((x) => x.dC.m)).toFixed(2)}, min ${Math.min(...g.map((x) => x.dC.m)).toFixed(2)} points`);
    console.log(`  choose vs keep: worse ${g.filter((x) => sig(x.dS) > 0).length}, better ${g.filter((x) => sig(x.dS) < 0).length}; mean ${(L.sum(g.map((x) => x.dS.m)) / g.length).toFixed(2)}, max ${Math.max(...g.map((x) => x.dS.m)).toFixed(2)} points; regret of choose against the better of keep/clip: mean ${(L.sum(g.map((x, i) => x.choose - best[i])) / g.length).toFixed(2)}, max ${Math.max(...g.map((x, i) => x.choose - best[i])).toFixed(2)}`);
  }
});
