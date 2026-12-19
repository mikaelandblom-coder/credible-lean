// Finding 92, the "Numerical" paragraph: the exact cost of aggregating cells to cohort means.
// Setting (thesis eq. (16), common mean): cell (j,t) has noise variance σⱼₜ² = s²/wⱼₜ, noise correlation ρ
// between cohorts in the same period (0 across periods), level variance τ² per cohort (independent), so
//   K̄[(i,s),(j,t)] = τ²δᵢⱼ + δₛₜ ρᵢⱼ σᵢₛ σⱼₛ   (ρᵢᵢ = 1).
// Predict μ_k (target cohort 1) by dᵀX with Σd = 1: MSE(d) = dᵀK̄d − 2τ²Σₜ d₍ₖ,ₜ₎ + τ².
// Cell-level BLUP d*: minimise over Σd = 1. Cohort-mean rule: d = Ac, A = the thesis's aggregation
// (cohort mean = Σₜ (wⱼₜ/wⱼ*) cell), c with Σc = 1 minimising MSE(Ac) (the BLUP on the cohort means).
// (i) of Finding 92: MSE(Ac) = MSE(d*) + (Ac − d*)ᵀK̄(Ac − d*). Printed: the cost = that extra term as % of
// MSE(d*), computed both ways (difference of two MSEs, and the quadratic form); they agree to rounding.
// τ² = s² = 1. Worlds: crossing shares (1,4;4,1), (1,9;9,1); proportional (1,2;2,4); ρ = 0;
// one cohort growing 20% a year (wₜ = 1.2ᵗ, t = 0…4) against a flat one (w = 1); (1,1.5;1.5,1).
// Run: node studies/runs/cohortmeans-cost.js (output in cohortmeans-cost.out.txt).
'use strict';

function solve(A, B) { // Gauss–Jordan, B a matrix (array of columns' rows): solves A X = B for vector B
  const n = A.length, M = A.map((r, i) => [...r, B[i]]);
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]];
    for (let r = 0; r < n; r++) if (r !== c) { const f = M[r][c] / M[c][c]; for (let k = c; k <= n; k++) M[r][k] -= f * M[c][k]; }
  }
  return M.map((r, i) => r[n] / r[i]);
}
const mv = (K, x) => K.map((r) => r.reduce((s, v, j) => s + v * x[j], 0));
const dot = (x, y) => x.reduce((s, v, i) => s + v * y[i], 0);

// minimise ½ xᵀQx − gᵀx subject to uᵀx = 1 (KKT system); returns x
function constrained(Q, g, u) {
  const n = Q.length, M = Array.from({ length: n + 1 }, (_, i) => Array.from({ length: n + 1 }, (_, j) =>
    i < n && j < n ? Q[i][j] : i < n ? u[i] : j < n ? u[j] : 0));
  return solve(M, [...g, 1]).slice(0, n);
}

function cost(w, rho, tau2 = 1, s2 = 1, k = 0) {
  const J = w.length, T = w[0].length, N = J * T, idx = (j, t) => j * T + t;
  const sg = (j, t) => Math.sqrt(s2 / w[j][t]);
  const K = Array.from({ length: N }, () => Array(N).fill(0));
  for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) for (let s = 0; s < T; s++) for (let t = 0; t < T; t++) {
    let v = i === j ? tau2 : 0;
    if (s === t) v += (i === j ? 1 : rho) * sg(i, s) * sg(j, t);
    K[idx(i, s)][idx(j, t)] = v;
  }
  const kvec = Array(N).fill(0); for (let t = 0; t < T; t++) kvec[idx(k, t)] = tau2;   // Cov(X, μ_k)
  const mse = (d) => dot(d, mv(K, d)) - 2 * dot(d, kvec) + tau2;
  const ones = Array(N).fill(1);
  const dstar = constrained(K, kvec, ones);                                           // cell-level BLUP
  const A = Array.from({ length: N }, () => Array(J).fill(0));                          // d = A c
  for (let j = 0; j < J; j++) { const ws = w[j].reduce((a, b) => a + b, 0); for (let t = 0; t < T; t++) A[idx(j, t)][j] = w[j][t] / ws; }
  const KA = Array.from({ length: J }, (_, a) => Array.from({ length: J }, (_, b) => {
    let s = 0; for (let p = 0; p < N; p++) for (let q = 0; q < N; q++) s += A[p][a] * K[p][q] * A[q][b]; return s; }));
  const Ak = Array.from({ length: J }, (_, a) => A.reduce((s, row, p) => s + row[a] * kvec[p], 0));
  const c = constrained(KA, Ak, Array(J).fill(1));                                      // BLUP on cohort means
  const dc = A.map((row) => dot(row, c));
  const diff = dc.map((x, i) => x - dstar[i]);
  const extraQ = dot(diff, mv(K, diff)), extraD = mse(dc) - mse(dstar);
  return { pct: 100 * extraQ / mse(dstar), pctDiff: 100 * extraD / mse(dstar), mseCell: mse(dstar) };
}

const rows = [
  ['crossing (1,4;4,1)', [[1, 4], [4, 1]], [0.3, 0.6, 0.9]],
  ['crossing (1,9;9,1)', [[1, 9], [9, 1]], [0.3, 0.6, 0.9]],
  ['proportional (1,2;2,4)', [[1, 2], [2, 4]], [0.3, 0.6, 0.9]],
  ['crossing (1,4;4,1), ρ = 0', [[1, 4], [4, 1]], [0]],
  ['20% growth vs flat, 5 years', [[1, 1.2, 1.44, 1.728, 2.0736], [1, 1, 1, 1, 1]], [0.3, 0.6]],
  ['(1,1.5;1.5,1)', [[1, 1.5], [1.5, 1]], [0.3, 0.6]],
];
console.log('Cost of cohort means against the cell-level BLUP (% of the cell-level MSE), τ² = s² = 1, target cohort 1.');
console.log('world                         ρ        cost %   (difference of MSEs)   cell MSE');
for (const [name, w, rhos] of rows) for (const rho of rhos) {
  const r = cost(w, rho);
  console.log(`${name.padEnd(29)} ${String(rho).padEnd(4)} ${r.pct.toFixed(3).padStart(10)}   ${r.pctDiff.toFixed(3).padStart(10)}   ${r.mseCell.toFixed(5)}`);
}
