// S115: a variance function σⱼ² = φ·rⱼᵖ (p̂ fitted) as the target of S89's κ form, in simulated compound-Poisson worlds where the
// true variance depends on the level (σⱼ² = φ μⱼᵖ, p = 0, 1, 1.75, 2; Lomax claims α = 5; levels gamma with CV c; unequal volumes).
// Built here, not in the engine; exploration (notes/variance-blend.md §7). Rate MSE against the true levels, BS = 100.
// Columns: BS, κ abs (S89), VF (σ̃ⱼ² = gⱼ, no per-class variance), VF κ (κ form with target gⱼ), VF κ p (the same with the true p, φ̂ fitted),
// oracle σ² (the TRUE σⱼ² into corrBS), VF κ cf (cross-fitted consumer: each half of the years blended with the other half's target, T ≥ 4;
// at T = 3 the column shows BS), then per-draw VF κ against κ abs, the MSE of σ̃ⱼ² against σⱼ² relative to κ abs, and p̂ quantiles.
// Run: node studies/runs/vc-varfn.js [draws]
'use strict';
const E = require('../../app/engine.js');
const K = require('./vc-kappa-lib.js');
const N = +(process.argv[2] || 200);
const sum = (a) => a.reduce((s, x) => s + x, 0);
const q = (a, p) => { const s = [...a].sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const f1 = (x) => x.toFixed(1).padStart(6);

function world(J, T, alpha, c, p, vol, spread) {
  const base = E.makeWorld({ J, T, spread, volume: vol, growth: 0.03, tau: 0.1, sigma: 1 });   // volumes only
  return { J, T, alpha, c, p, w: base.w, M: E.lomaxMoments(alpha) };
}
// μⱼ = 1·gamma(CV c) (mean 1), σⱼ² = φ μⱼᵖ with φ = 20 (at μ = 1), claim rate λⱼ = μⱼ²(m₂/m₁²)/σⱼ² per unit volume.
function drawW(W, r) {
  const { J, alpha, c, p, M } = W, k = 1 / (c * c), mu = [], s2 = [], X = [];
  for (let j = 0; j < J; j++) { mu.push(Math.max(r.gamma(k) / k, 0.02)); s2.push(20 * Math.pow(mu[j], p)); }
  for (let j = 0; j < J; j++) {
    const lam = mu[j] * mu[j] * (M.m2 / (M.m1 * M.m1)) / s2[j];
    X.push(W.w[j].map((w) => { const n = lam * w; return w > 0 ? mu[j] + Math.sqrt(s2[j] / w) * E.claimNoise(r, n, alpha) : 0; }));
  }
  return { levels: mu, s2, data: { X, w: W.w } };
}
// Cross-fitted consumer (Finding 35 (a)): the target of one half of the years comes from the other half's BS rate (φ̂, p̂ from all years),
// each half is blended with its own κ form, and the two rate vectors are averaged. T ≥ 4 only.
function vfCrossFit(data) {
  const T = data.X[0].length, info = {}; K.vfTarget(data, info);
  const half = (ts) => ({ X: data.X.map((r) => ts.map((t) => r[t])), w: data.w.map((r) => ts.map((t) => r[t])) });
  const A = half([...Array(T).keys()].filter((t) => t % 2 === 0)), B = half([...Array(T).keys()].filter((t) => t % 2 === 1));
  const tgt = (D) => E.fitBS(D).rates.map((x) => info.phi * Math.pow(Math.max(x, 1e-9), info.p));
  const gA = tgt(A), gB = tgt(B);
  const rB = K.blendOn(B, K.kappaFit(B, () => gA).s2).rates, rA = K.blendOn(A, K.kappaFit(A, () => gB).s2).rates;
  return rA.map((x, j) => (x + rB[j]) / 2);
}
const sdist = (a, t) => sum(a.map((x, j) => (x - t[j]) ** 2)) / a.length;

function run(label, W) {
  const names = ['BS', 'κ abs', 'VF', 'VF κ', 'VF κ p', 'oracle σ²', 'VF κ cf'], acc = names.map(() => 0), vs = [0, 0, 0, 0], ph = [], zr = [], rr = [];
  const r = E.rng(11);
  for (let n = 0; n < N; n++) {
    const { levels, s2, data } = drawW(W, r), info = {};
    const kf = K.kappaFit(data, false), g = K.vfTarget(data, info), vk = K.kappaFit(data, (d) => K.vfTarget(d)), vp = K.kappaFit(data, (d) => K.vfTarget(d, null, W.p));
    const R = [E.fitBS(data).rates, K.blendOn(data, kf.s2).rates, K.blendOn(data, g).rates, K.blendOn(data, vk.s2).rates, K.blendOn(data, vp.s2).rates, K.blendOn(data, s2).rates, W.T >= 4 ? vfCrossFit(data) : E.fitBS(data).rates];
    const se = R.map((x) => E.weightedSE(data, x, levels));
    se.forEach((x, i) => { acc[i] += x; }); rr.push(se[3] / se[1]);
    [kf.s2, g, vk.s2, vp.s2].forEach((x, i) => { vs[i] += sdist(x, s2); });
    ph.push(info.p); zr.push(sum(vk.zeta) / sum(kf.zeta.map((z) => z || 1e-9)));
  }
  console.log(`  ${label.padEnd(30)} ${acc.map((x) => f1(100 * x / acc[0])).join('')} | VF κ vs κ abs per draw: median ${(100 * q(rr, 0.5)).toFixed(0)} P90 ${(100 * q(rr, 0.9)).toFixed(0)}`
    + ` | σ̃² MSE vs κ abs (VF, VF κ, VF κ p): ${vs.slice(1).map((x) => (100 * x / vs[0]).toFixed(0)).join(' / ')} | p̂ ${q(ph, 0.1).toFixed(2)} / ${q(ph, 0.5).toFixed(2)} / ${q(ph, 0.9).toFixed(2)}`);
}
console.log(`σⱼ² = 20 μⱼᵖ, Lomax α, ${N} draws, volume 200 middle, spread 2; columns BS, κ abs, VF, VF κ, VF κ p (true p), oracle σ² (true σⱼ² into corrBS), VF κ cf (cross-fitted consumer, T ≥ 4)`);
for (const [J, T, alpha, c] of [[20, 3, 5, 0.3], [40, 5, 5, 0.3], [40, 5, 5, 0.6], [40, 8, 5, 0.3]])
  for (const p of [0, 1, 1.75, 2]) run(`J=${J} T=${T} α=${alpha} CV(μ)=${c} p=${p}`, world(J, T, alpha, c, p, 200, 2));
