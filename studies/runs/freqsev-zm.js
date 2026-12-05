// S117. Purpose: Finding 72 outside one-statistic families. Zero-inflated (zero-modified, π ≥ 0)
// Poisson counts with a gamma prior on λ: a cohort of W policies, each claim-free with probability
// π + (1 − π)e^{−λ}, else zero-truncated Poisson(λ); rate φ = (1 − π)λ, π known (the collective's).
// The posterior mean E[φ | N, Z] (Z = claim-free policies) depends on two statistics, so no
// credibility on N alone is Bayes. Compare, exact sums over (N, Z) and quadrature over λ:
//   split pricing with frequency from BS on N, from two-statistic credibility on (N, Z) (best
//   affine in N and Z; Boucher & Denuit 2008), or from the Bayes E[φ | N, Z] (≤ totals by
//   FreqSev.integral_sq_mul_sub_mul_le_affine with n = σ(N, Z)), against BS on the totals T;
// and how far the two-statistic credibility is from E[φ | N, Z].
// Severity as S116: ψ mean 1, CV(ψ) = τ_Y, claims sd σ given ψ, BS severity given N claims.
// COM-Poisson with uncertain ν has the same two-statistic form (Σx, Σ log x!; Kadane et al. 2006).
// Run: node studies/runs/freqsev-zm.js
'use strict';

const LN = (x) => Math.log(x);
function gammaGrid(mean, cv, K = 800) {
  const k = 1 / (cv * cv), r = k / mean, a = LN(mean * 1e-7), b = LN(mean * (1 + 16 * cv)), h = (b - a) / K;
  const th = [], w = []; let s = 0;
  for (let i = 0; i < K; i++) { const t = Math.exp(a + (i + 0.5) * h); th.push(t); w.push(Math.exp(k * LN(t) - r * t)); s += w[i]; }
  return { th, w: w.map((x) => x / s) };
}
const lfact = [0]; for (let i = 1; i < 5000; i++) lfact.push(lfact[i - 1] + LN(i));
// log r(n, k), r = k!S(n, k)/n!: r(n, k) = (k/n)(r(n−1, k) + r(n−1, k−1))
function logR(nmax, W) {
  const R = []; for (let n = 0; n <= nmax; n++) R.push(new Float64Array(W + 1).fill(-Infinity));
  R[0][0] = 0;
  const lse = (a, b) => (a === -Infinity ? b : b === -Infinity ? a : Math.max(a, b) + Math.log1p(Math.exp(-Math.abs(a - b))));
  for (let n = 1; n <= nmax; n++) for (let k = 1; k <= Math.min(n, W); k++) R[n][k] = LN(k / n) + lse(R[n - 1][k], R[n - 1][k - 1]);
  return R;
}

// frequency side of one world: sums over (n, z)
function freqWorld(pi, lam, cv, W) {
  const { th, w } = gammaGrid(lam, cv), lhi = th[th.length - 1];
  const nmax = Math.ceil(W * lhi + 10 * Math.sqrt(W * lhi) + 20), R = logR(nmax, W);
  const sz = (nmax + 1) * (W + 1), P = new Float64Array(sz), A1 = new Float64Array(sz), A2 = new Float64Array(sz);
  const lbin = (z) => lfact[W] - lfact[z] - lfact[W - z];
  let mass = 0;
  for (let i = 0; i < th.length; i++) {
    const l = th[i], f = (1 - pi) * l, q0 = pi + (1 - pi) * Math.exp(-l), l1e = Math.log(-Math.expm1(-l));
    for (let z = 0; z <= W; z++) {
      const k = W - z, lz = lbin(z) + (z ? z * LN(q0) : 0) + (k ? k * LN(1 - q0) : 0);
      if (k === 0) { const p = Math.exp(lz) * w[i]; P[z] += p; A1[z] += p * f; A2[z] += p * f * f; mass += p; continue; }
      const base = lz - k * l - k * l1e;
      for (let n = k; n <= nmax; n++) {
        const p = Math.exp(base + n * LN(l) + R[n][k]) * w[i]; if (p === 0 && n > k + 5 * W * l + 50) break;
        const j = n * (W + 1) + z; P[j] += p; A1[j] += p * f; A2[j] += p * f * f; mass += p;
      }
    }
  }
  // moments
  let EN = 0, EZ = 0, ENN = 0, EZZ = 0, ENZ = 0, Ef = 0, Ef2 = 0, EfN = 0, EfZ = 0;
  for (let n = 0; n <= nmax; n++) for (let z = 0; z <= W; z++) {
    const j = n * (W + 1) + z, p = P[j]; if (!p) continue;
    EN += n * p; EZ += z * p; ENN += n * n * p; EZZ += z * z * p; ENZ += n * z * p;
    Ef += A1[j]; Ef2 += A2[j]; EfN += n * A1[j]; EfZ += z * A1[j];
  }
  const vN = ENN - EN * EN, vZ = EZZ - EZ * EZ, cNZ = ENZ - EN * EZ, cfN = EfN - Ef * EN, cfZ = EfZ - Ef * EZ, vf = Ef2 - Ef * Ef;
  const bs = { b: cfN / vN }; bs.a = Ef - bs.b * EN;
  const det = vN * vZ - cNZ * cNZ;
  const two = det > 1e-12 * vN * vZ ? { bN: (vZ * cfN - cNZ * cfZ) / det, bZ: (vN * cfZ - cNZ * cfN) / det } : { bN: bs.b, bZ: 0 };
  two.a = Ef - two.bN * EN - two.bZ * EZ;
  return { W, nmax, P, A1, A2, EN, ENN, Ef, Ef2, EfN, vf, bs, two, mass };
}

function compare(F, tauY, sig) {
  const { W, nmax, P, A1, A2 } = F, EY2 = 1 + tauY * tauY, s2 = sig * sig, t2 = tauY * tauY;
  const MY = (n) => t2 * s2 / (n * t2 + s2);
  const preds = {
    bs: (n) => F.bs.a + F.bs.b * n,
    two: (n, z) => F.two.a + F.two.bN * n + F.two.bZ * z,
    bayes: (n, z, pm) => pm,
  };
  const split = { bs: 0, two: 0, bayes: 0 }, fmse = { bs: 0, two: 0, bayes: 0 };
  for (let n = 0; n <= nmax; n++) for (let z = 0; z <= W; z++) {
    const j = n * (W + 1) + z, p = P[j]; if (!p) continue;
    const pm = A1[j] / p, c2 = A2[j] / p;
    for (const key of Object.keys(preds)) {
      const f = preds[key](n, z, pm), e2 = c2 - 2 * f * pm + f * f;
      fmse[key] += p * e2;
      split[key] += p * (f * f * MY(n) + EY2 * e2 + 2 * f * MY(n) * (pm - f));
    }
  }
  const VP = F.Ef2 * EY2 - F.Ef * F.Ef, VT = s2 * F.EN + EY2 * F.ENN - F.EN * F.EN, CPT = EY2 * F.EfN - F.Ef * F.EN;
  const totals = VP - CPT * CPT / VT;
  return { r: { bs: split.bs / totals, two: split.two / totals, bayes: split.bayes / totals }, fmse };
}

module.exports = { freqWorld, compare };
if (require.main !== module) return;

const pis = [0, 0.3, 0.6, 0.9], lams = [0.2, 0.5, 2], cvs = [0.5, 1], Ws = [1, 5, 20], tauYs = [0.25, 1], sigs = [0.3, 1, 3];
console.log('Zero-inflated Poisson (π known) with gamma λ: split pricing against BS on the totals, exact sums.');
console.log(`Grid: π ${pis}, λ̄ ${lams}, CV(λ) ${cvs}, W ${Ws} policies, CV(ψ) ${tauYs}, σ/m_Y ${sigs}.`);
console.log('Frequency MSE in % of Var φ: BS on N, two-statistic (N, Z), Bayes E[φ|N,Z]; excess = (two − Bayes)/Bayes.');
console.log('Split/totals MSE ratio for each frequency predictor: min–max over the 6 severity worlds.\n');
console.log('  π    λ̄   CV  W  | freq MSE %: BS    two   Bayes  excess | split/totals: BS-freq      two-stat      Bayes        | Z coef/N coef  mass');
const all = { bs: [], two: [], bayes: [] }, excess = [];
for (const pi of pis) for (const lam of lams) for (const cv of cvs) for (const W of Ws) {
  const F = freqWorld(pi, lam, cv, W), rs = [];
  let fm;
  for (const tY of tauYs) for (const sg of sigs) { const c = compare(F, tY, sg); rs.push(c.r); fm = c.fmse; }
  const mm = (k) => { const v = rs.map((r) => r[k]); all[k].push(...v); return `${Math.min(...v).toFixed(4)}–${Math.max(...v).toFixed(4)}`; };
  const ex = (fm.two - fm.bayes) / fm.bayes; excess.push({ ex, pi, lam, cv, W });
  const pc = (x) => (100 * x / F.vf).toFixed(2).padStart(6);
  console.log(`${pi.toFixed(1).padStart(4)} ${String(lam).padStart(4)} ${String(cv).padStart(4)} ${String(W).padStart(2)}  | ${pc(fm.bs)} ${pc(fm.two)} ${pc(fm.bayes)} ${(100 * ex).toFixed(2).padStart(6)}% | ${mm('bs')}  ${mm('two')}  ${mm('bayes')} | ${(F.two.bZ / F.two.bN).toFixed(3).padStart(7)}  ${F.mass.toFixed(6)}`);
}
console.log('\nOver all 432 worlds:');
for (const k of ['bs', 'two', 'bayes']) {
  const v = all[k]; console.log(`  split with ${k.padEnd(5)} frequency: ratio ${Math.min(...v).toFixed(4)}–${Math.max(...v).toFixed(4)}, above 1 in ${v.filter((x) => x > 1 + 1e-9).length}`);
}
const ew = excess.reduce((a, b) => (b.ex > a.ex ? b : a));
console.log(`  two-statistic excess over Bayes: max ${(100 * ew.ex).toFixed(2)}% (π ${ew.pi}, λ̄ ${ew.lam}, CV ${ew.cv}, W ${ew.W}); median ${(100 * excess.map((e) => e.ex).sort((a, b) => a - b)[excess.length >> 1]).toFixed(2)}%`);
