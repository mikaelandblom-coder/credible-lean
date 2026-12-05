// S119. Purpose: S118's counterexample (split with the best affine frequency in (N, Z) loses to BS on
// the totals by 1.6%) asks for a pricer that never loses to either. Projection: the best linear
// predictor of the pure premium φψ in span{1, T, ψ̂, Nψ̂, Zψ̂} contains both the split pricer
// φ̂(N, Z)ψ̂ = aψ̂ + b_N Nψ̂ + b_Z Zψ̂ and the totals pricer c₀ + c₁T, so its MSE is ≤ both (Lean
// FreqSev.span_le_split_and_totals, from Core.integral_sq_portLin_sub_le_of_normal). Also the optimal α-blend
// α·split + (1 − α)·totals (a point of the same span). All exact sums over (N, Z): given N = n the
// severity side has ψ̂ = (k + T)/(n + k), k = σ²/τ_Y², and E[ψ̂ ψ], E[T ψ], E[T²], E[ψ̂²], E[T ψ̂] in
// closed form; the regressors are linear in (1, T, ψ̂) with weights known to (n, z).
// Ratio = MSE / MSE of BS on the totals. Expected: span ≤ min(split, 1) in every world.
// Run: node studies/runs/freqsev-zm-span.js
'use strict';
const { freqWorld } = require('./freqsev-zm.js');
const { ratios, solve } = require('./freqsev-zm-bound.js');

const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
const quad = (G, c, d) => dot(c, G.map((r) => dot(r, d)));

// Gram matrix G = E[r rᵀ], cross moments h = E[r φψ], E[(φψ)²] for r = (1, T, ψ̂, Nψ̂, Zψ̂)
function moments(F, tY, sig) {
  const { W, nmax, P, A1 } = F, EY2 = 1 + tY * tY, s2 = sig * sig, k = s2 / (tY * tY), d = 5;
  const G = [...Array(d)].map(() => Array(d).fill(0)), h = Array(d).fill(0);
  for (let n = 0; n <= nmax; n++) {
    const q = n + k, ES2 = n * s2 + n * n * EY2;
    // moments of u = (1, T, ψ̂) given N = n, and E[ψ u | n]
    const Mu = [[1, n, 1], [n, ES2, (k * n + ES2) / q], [1, (k * n + ES2) / q, (k * k + 2 * k * n + ES2) / (q * q)]];
    const mpu = [1, n * EY2, (k + n * EY2) / q];
    for (let z = 0; z <= W; z++) {
      const j = n * (W + 1) + z, p = P[j]; if (!p) continue;
      const L = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 0, n], [0, 0, z]];
      for (let a = 0; a < d; a++) {
        h[a] += A1[j] * dot(L[a], mpu);
        for (let b = 0; b < d; b++) G[a][b] += p * quad(Mu, L[a], L[b]);
      }
    }
  }
  return { G, h, EX2: F.Ef2 * EY2 };
}

// G c = h. The five regressors are collinear: the BS severity satisfies (N + k)ψ̂ = k + T (m_Y = 1),
// so Nψ̂ = k + T − kψ̂ and G is singular; the span is span{1, T, ψ̂, Zψ̂}. Solve on those four
// (equilibrated by the diagonal), weight 0 on Nψ̂; the MSE from the full quadratic form.
function bestLin(G, h) {
  const idx = [0, 1, 2, 4], D = idx.map((i) => Math.sqrt(G[i][i]));
  const Gs = idx.map((i, a) => idx.map((j, b) => G[i][j] / (D[a] * D[b]))), hs = idx.map((i, a) => h[i] / D[a]);
  const cs = solve(Gs, hs), c = Array(5).fill(0);
  idx.forEach((i, a) => { c[i] = cs[a] / D[a]; });
  return c;
}

function compareSpan(F, tY, sig) {
  const { G, h, EX2 } = moments(F, tY, sig), s2 = sig * sig, EY2 = 1 + tY * tY;
  const mse = (c) => EX2 - 2 * dot(c, h) + quad(G, c, c);
  const VT = s2 * F.EN + EY2 * F.ENN - F.EN * F.EN, CPT = EY2 * F.EfN - F.Ef * F.EN;
  const c1 = CPT / VT, cTot = [F.Ef - c1 * F.EN, c1, 0, 0, 0];
  const cTwo = [0, 0, F.two.a, F.two.bN, F.two.bZ], cBs = [0, 0, F.bs.a, F.bs.b, 0];
  const tot = mse(cTot), cSpan = bestLin(G, h), span = mse(cSpan);
  const res = Math.max(...G.map((r, i) => Math.abs(dot(r, cSpan) - h[i]) / Math.sqrt(r[i] * EX2)));
  // optimal blend α·split + (1 − α)·totals: errors e₁, e₂; α* = E[e₂(e₂ − e₁)] / E(e₁ − e₂)²
  const dlt = cTwo.map((x, i) => x - cTot[i]), alpha = (dot(dlt, h) - quad(G, dlt, cTot)) / quad(G, dlt, dlt);
  const blend = mse(cTot.map((x, i) => x + alpha * dlt[i]));
  const r = ratios(F, tY, sig);
  return {
    two: mse(cTwo) / tot, bsN: mse(cBs) / tot, blend: blend / tot, span: span / tot, bayes: r.bayes, alpha,
    res, chk: Math.max(Math.abs(mse(cTwo) / tot - r.two), Math.abs(mse(cBs) / tot - r.bsN),
      Math.abs(tot - (F.Ef2 * EY2 - F.Ef * F.Ef - CPT * CPT / VT)) / tot),
  };
}

const pis = [0.6, 0.9], lams = [0.5, 1, 2], cvs = [1, 2, 3], Ws = [5, 20, 40], tauYs = [1, 2, 4], sigs = [1, 3, 10];
const keys = ['bsN', 'two', 'blend', 'span', 'bayes'];
console.log('Zero-inflated Poisson (π known), gamma λ: MSE / MSE of BS on the totals, exact sums (S118 grid).');
console.log(`Grid: π ${pis}, λ̄ ${lams}, CV(λ) ${cvs}, W ${Ws}, CV(ψ) ${tauYs}, σ/m_Y ${sigs}.`);
console.log('bsN, two: split with BS frequency on N, on (N, Z); blend: best α·split(N, Z) + (1 − α)·totals;');
console.log('span: best linear in {1, T, ψ̂, Nψ̂, Zψ̂}; bayes: E[φ | N, Z]·ψ̂. Max over the 9 severity worlds;');
console.log('gain = max over severity worlds of 1 − span/min(two, 1).\n');
console.log('  π   λ̄  CV  W  |   bsN     two    blend    span   bayes  |  gain   α range');
const all = {}; for (const k of keys) all[k] = [];
let viol = 0, chk = 0, res = 0, maxGain = 0;
for (const pi of pis) for (const lam of lams) for (const cv of cvs) for (const W of Ws) {
  const F = freqWorld(pi, lam, cv, W), mx = {}; for (const k of keys) mx[k] = -Infinity;
  let gain = 0, aLo = Infinity, aHi = -Infinity;
  for (const tY of tauYs) for (const sg of sigs) {
    const r = compareSpan(F, tY, sg);
    for (const k of keys) { all[k].push(r[k]); mx[k] = Math.max(mx[k], r[k]); }
    if (r.span > Math.min(r.two, r.blend, 1) + 1e-9) viol++;
    chk = Math.max(chk, r.chk); res = Math.max(res, r.res); gain = Math.max(gain, 1 - r.span / Math.min(r.two, 1));
    aLo = Math.min(aLo, r.alpha); aHi = Math.max(aHi, r.alpha);
  }
  maxGain = Math.max(maxGain, gain);
  console.log(`${pi.toFixed(1)} ${String(lam).padStart(3)} ${String(cv).padStart(3)} ${String(W).padStart(2)}  | ${keys.map((k) => mx[k].toFixed(4)).join('  ')} | ${(100 * gain).toFixed(2).padStart(5)}%  ${aLo.toFixed(2)}–${aHi.toFixed(2)}`);
}
console.log(`\nOver all ${all.span.length} worlds: max ratio, and worlds above 1:`);
for (const k of keys) console.log(`  ${k.padEnd(6)} ${Math.max(...all[k]).toFixed(4)}  ${all[k].filter((x) => x > 1 + 1e-9).length}`);
console.log(`span above min(two, blend, totals): ${viol} worlds (expected 0); largest gain of span over min(two, totals): ${(100 * maxGain).toFixed(2)}%`);
console.log(`check against S118 (split two, split bsN, totals): max deviation ${chk.toExponential(1)}; normal equations (all 5): max scaled residual ${res.toExponential(1)}`);

console.log('\nNamed worlds:');
for (const [pi, lam, cv, W, tY, sg, name] of [[0.9, 1, 3, 40, 4, 10, 'S118 counterexample'], [0.9, 0.2, 3, 40, 4, 10, 'S118 weighted-fit world, λ̄ 0.2']]) {
  const r = compareSpan(freqWorld(pi, lam, cv, W), tY, sg);
  console.log(`  ${name} (π ${pi}, λ̄ ${lam}, CV(λ) ${cv}, W ${W}, CV(ψ) ${tY}, σ/m_Y ${sg}): `
    + keys.map((k) => `${k} ${r[k].toFixed(4)}`).join(', ') + `, α ${r.alpha.toFixed(3)}`);
}
