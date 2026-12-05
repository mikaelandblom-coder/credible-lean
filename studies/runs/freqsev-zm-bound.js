// S118. Purpose: S117's open question: can split pricing with the best affine frequency in (N, Z)
// lose to BS on the totals? Exact identity (Lean FreqSev.integral_sq_sub_eq_add_of_condMean with
// F̂ := E[φ | N, Z], u = φ̂a, v = φ̂b): for any frequency φ̂(N, Z),
//   MSE(φ̂ψ̂) = MSE(E[φ | N, Z]·ψ̂) + E[ψ̂² (E[φ | N, Z] − φ̂)²],
// and E[ψ̂² | N] = m_Y² + τ_Y²·z(N) grows with the severity credibility z(N) = N/(N + k). So the
// split loses only what the frequency misses, weighted towards cohorts with many claims. Compare,
// on zero-inflated Poisson with gamma λ (S117's model, wider grid: heavier λ tails, CV(ψ) up to 4):
//   BS on N; two-statistic on (N, Z); three-statistic on (N, Z, N/(W − Z)); the two-statistic fit
//   weighted by E[ψ̂² | N] (best affine in (N, Z) for the split pricer); BS on N weighted the same
//   way; Bayes E[φ | N, Z]. Ratio = split MSE / MSE of BS on the totals.
// Run: node studies/runs/freqsev-zm-bound.js
'use strict';
const { freqWorld } = require('./freqsev-zm.js');

function solve(A, b) { // Gauss–Jordan; a singular column gets coefficient 0
  const n = b.length, M = A.map((r, i) => [...r, b[i]]);
  for (let i = 0; i < n; i++) {
    let p = i; for (let j = i + 1; j < n; j++) if (Math.abs(M[j][i]) > Math.abs(M[p][i])) p = j;
    [M[i], M[p]] = [M[p], M[i]]; if (Math.abs(M[i][i]) < 1e-13) continue;
    for (let j = 0; j < n; j++) if (j !== i) { const f = M[j][i] / M[i][i]; for (let k = i; k <= n; k++) M[j][k] -= f * M[i][k]; }
  }
  return M.map((r, i) => (Math.abs(r[i]) < 1e-13 ? 0 : r[n] / r[i]));
}
// best affine predictor of φ in the features, weight wt(n) (least squares on E[φ | n, z])
function fit(F, feat, wt) {
  const { W, nmax, P, A1 } = F, d = feat(0, 0).length;
  const G = [...Array(d)].map(() => Array(d).fill(0)), h = Array(d).fill(0);
  for (let n = 0; n <= nmax; n++) for (let z = 0; z <= W; z++) {
    const j = n * (W + 1) + z, p = P[j]; if (!p) continue;
    const x = feat(n, z), pm = A1[j] / p, w = p * wt(n);
    for (let a = 0; a < d; a++) { h[a] += w * x[a] * pm; for (let b = 0; b < d; b++) G[a][b] += w * x[a] * x[b]; }
  }
  const c = solve(G, h);
  return (n, z) => { const x = feat(n, z); let s = 0; for (let a = 0; a < d; a++) s += c[a] * x[a]; return s; };
}

function ratios(F, tY, sig) {
  const { W, nmax, P, A1, A2 } = F, EY2 = 1 + tY * tY, s2 = sig * sig, t2 = tY * tY;
  const MY = (n) => t2 * s2 / (n * t2 + s2), w = (n) => EY2 - MY(n); // w(n) = E[ψ̂² | N = n]
  const R = (n, z) => (z === W ? 0 : n / (W - z)), one = () => 1;
  const preds = {
    bsN: fit(F, (n) => [1, n], one),
    bsNw: fit(F, (n) => [1, n], w),
    two: fit(F, (n, z) => [1, n, z], one),
    twoW: fit(F, (n, z) => [1, n, z], w),
    three: fit(F, (n, z) => [1, n, z, R(n, z)], one),
  };
  let sB = 0; const gap = {}; for (const k in preds) gap[k] = 0;
  for (let n = 0; n <= nmax; n++) for (let z = 0; z <= W; z++) {
    const j = n * (W + 1) + z, p = P[j]; if (!p) continue;
    const pm = A1[j] / p, V = A2[j] / p - pm * pm;
    sB += p * (EY2 * V + pm * pm * MY(n));
    for (const k in preds) { const e = pm - preds[k](n, z); gap[k] += p * w(n) * e * e; }
  }
  const VP = F.Ef2 * EY2 - F.Ef * F.Ef, VT = s2 * F.EN + EY2 * F.ENN - F.EN * F.EN, CPT = EY2 * F.EfN - F.Ef * F.EN;
  const tot = VP - CPT * CPT / VT, r = { bayes: sB / tot };
  for (const k in preds) r[k] = (sB + gap[k]) / tot;
  return r;
}

module.exports = { fit, ratios, solve };
if (require.main !== module) return;

const pis = [0.6, 0.9], lams = [0.5, 1, 2], cvs = [1, 2, 3], Ws = [5, 20, 40], tauYs = [1, 2, 4], sigs = [1, 3, 10];
const keys = ['bsN', 'bsNw', 'two', 'twoW', 'three', 'bayes'];
console.log('Zero-inflated Poisson (π known), gamma λ: split/totals MSE ratio by frequency predictor, exact sums.');
console.log(`Grid: π ${pis}, λ̄ ${lams}, CV(λ) ${cvs}, W ${Ws}, CV(ψ) ${tauYs}, σ/m_Y ${sigs}.`);
console.log('Max over the 9 severity worlds. bsN: BS on N; bsNw: same, fitted with weight E[ψ̂²|N]; two: (N, Z);');
console.log('twoW: (N, Z) weighted; three: (N, Z, N/(W − Z)); bayes: E[φ | N, Z].\n');
console.log('  π   λ̄  CV  W  |   bsN    bsNw    two    twoW   three   bayes  | mass');
const all = {}; for (const k of keys) all[k] = [];
let worst = null;
for (const pi of pis) for (const lam of lams) for (const cv of cvs) for (const W of Ws) {
  const F = freqWorld(pi, lam, cv, W), mx = {}; for (const k of keys) mx[k] = -Infinity;
  for (const tY of tauYs) for (const sg of sigs) {
    const r = ratios(F, tY, sg);
    for (const k of keys) { all[k].push(r[k]); mx[k] = Math.max(mx[k], r[k]); }
    if (!worst || r.two > worst.r.two) worst = { r, pi, lam, cv, W, tY, sg };
  }
  console.log(`${pi.toFixed(1)} ${String(lam).padStart(3)} ${String(cv).padStart(3)} ${String(W).padStart(2)}  | ${keys.map((k) => mx[k].toFixed(4)).join('  ')} | ${F.mass.toFixed(9)}`);
}
console.log(`\nOver all ${all.two.length} worlds: max ratio, and worlds above 1:`);
for (const k of keys) console.log(`  ${k.padEnd(6)} ${Math.max(...all[k]).toFixed(4)}  ${all[k].filter((x) => x > 1 + 1e-9).length}`);
const w = worst; console.log(`Worst two-statistic world: π ${w.pi}, λ̄ ${w.lam}, CV(λ) ${w.cv}, W ${w.W}, CV(ψ) ${w.tY}, σ/m_Y ${w.sg}: `
  + keys.map((k) => `${k} ${w.r[k].toFixed(4)}`).join(', '));
