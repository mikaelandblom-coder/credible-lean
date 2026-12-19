// Finding 5, the J ≥ 4 converse counterexample (Lean covers J = 3: Model.equalCov_of_b_eq_z).
// Equal σⱼ and a correlation matrix with equal row sums (but not equal entries) still give
// b = z/z_* = u/J. Definitions as in the repo: K = Σ + τ²I (cohort means' covariance, level
// covariance L = τ²I); portfolio weights b = K⁻¹u/(uᵀK⁻¹u) (Core GLS); the best factor of
// eq. (7) with L = τ²I is zⱼ = τ²(1 − bⱼ)/((eⱼ − b)ᵀK(eⱼ − b)) (FINDINGS 93's identity).
// Checks: (1) Σ ≻ 0 and row sums equal; (2) b = u/J; (3) b = z/z_* to rounding;
// (4) z also equals the equal-covariance formula τ²/(τ² + σⱼⱼ − c̄ⱼ) with c̄ⱼ the row mean of the off-diagonal
//     covariances (0.2 for every j): equal row sums act like a common covariance in K⁻¹u.
// Run: node studies/runs/equalcov-converse.js (output in equalcov-converse.out.txt).
'use strict';

function solve(A, B) { // Gauss–Jordan with partial pivoting; B is a vector
  const n = A.length, M = A.map((r, i) => [...r, B[i]]);
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]];
    for (let r = 0; r < n; r++) if (r !== c) { const f = M[r][c] / M[c][c]; for (let k = c; k <= n; k++) M[r][k] -= f * M[c][k]; }
  }
  return M.map((r, i) => r[n] / r[i]);
}
const quad = (K, x, y) => x.reduce((s, xi, i) => s + xi * K[i].reduce((t, kij, j) => t + kij * y[j], 0), 0);
const minEig = (S) => { // smallest eigenvalue by shifted power iteration
  const n = S.length; let big = 0; for (const r of S) big = Math.max(big, r.reduce((a, x) => a + Math.abs(x), 0));
  let v = Array.from({ length: n }, (_, i) => 1 + 0.1 * i);
  for (let it = 0; it < 5000; it++) {
    const w = v.map((_, i) => big * v[i] - S[i].reduce((s, x, j) => s + x * v[j], 0));
    const nr = Math.hypot(...w); v = w.map((x) => x / nr);
  }
  return quad(S, v, v) / quad(S.map((r, i) => r.map((_, j) => +(i === j))), v, v);
};

const cov = { '12': 0.5, '13': -0.1, '14': 0.2, '23': 0.2, '24': -0.1, '34': 0.5 };
const J = 4, sigma2 = 1;
const Sig = Array.from({ length: J }, (_, i) => Array.from({ length: J }, (_, j) => i === j ? sigma2 : cov[`${Math.min(i, j) + 1}${Math.max(i, j) + 1}`]));
console.log('Σ (σⱼ = 1, off-diagonal covariances 0.5, −0.1, 0.2, 0.2, −0.1, 0.5):');
for (const r of Sig) console.log('  ' + r.map((x) => x.toFixed(2).padStart(6)).join(' '));
console.log('row sums of Σ:', Sig.map((r) => r.reduce((a, b) => a + b, 0).toFixed(6)).join(' '), ' smallest eigenvalue:', minEig(Sig).toFixed(4), '(> 0: Σ is a covariance matrix)');
console.log('\nτ²      b                                    z                                    z/z_*                                 max|b − 1/J|  max|b − z/z_*|  max|z − formula with c̄ⱼ|');
const u = Array(J).fill(1);
for (const tau2 of [0.1, 0.5, 1, 2, 10]) {
  const K = Sig.map((r, i) => r.map((x, j) => x + (i === j ? tau2 : 0)));
  const Kinv_u = solve(K, u), s = Kinv_u.reduce((a, b) => a + b, 0), b = Kinv_u.map((x) => x / s);
  const z = b.map((bj, j) => { const e = u.map((_, i) => (i === j ? 1 : 0) - b[i]); return tau2 * (1 - bj) / quad(K, e, e); });
  const zs = z.reduce((a, c) => a + c, 0), zr = z.map((x) => x / zs);
  // the equal-covariance formula with cⱼ the row mean of the off-diagonal covariances (= 0.2 for every j)
  const zEq = Sig.map((r, j) => tau2 / (tau2 + r[j] - (r.reduce((a, c) => a + c, 0) - r[j]) / (J - 1)));
  const f = (v) => '[' + v.map((x) => x.toFixed(4)).join(' ') + ']';
  console.log(`${String(tau2).padEnd(7)} ${f(b)}  ${f(z)}  ${f(zr)}  ${Math.max(...b.map((x) => Math.abs(x - 1 / J))).toExponential(1)}  ${Math.max(...b.map((x, j) => Math.abs(x - zr[j]))).toExponential(1)}  ${Math.max(...z.map((x, j) => Math.abs(x - zEq[j]))).toExponential(1)}`);
}
console.log('\nReading: b = z/z_* = u/J (1/4 each) for every τ², although the covariances are not equal. So for J ≥ 4 the');
console.log('converse of Finding 5 fails: equal covariances are sufficient, not necessary (J = 3: necessary, Lean).');
