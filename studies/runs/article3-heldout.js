// Article 3 (paper/journal/a3/article.tex), Hachemeister held-out illustration (S182), an AT-FITTED-MOMENTS illustration, not a test.
// Run: node studies/runs/article3-heldout.js (output: article3-heldout.out.txt).
//
// For k = 4, 6, 8: E.fitVC on the first k quarters; the fitted model read as the cell model (M2) as in Part 1 of article3-realdata.js
// (cov of cells (i,s),(j,t) = delta_ij tau2 + delta_st rho_ij sigma_i sigma_j / sqrt(w_is w_jt)). Target for state j: the claim-weighted mean of
// the HELD-OUT quarters k+1..12, Y_j = level_j + held-out noise. Two predictors from the first k quarters:
//   cell predictor   = best unbiased linear predictor on the 5k cells, fitted K;
//   means rule       = E.fitVC rates (z m_j + (1-z) sum b m: the restricted blend of the state mean and the portfolio level; scored with its own
//                      weights, not the best rule on the means: the price of Part 1, S181, is reported beside it as 'level price').
// Reported: (1) error under the fitted model (expected squared error, the S181 price on the first-k cells next to it);
//           (2) realized squared error against the actual held-out means (5 states, one split: noise, not evidence).
'use strict';
const E = require('../../app/engine.js');
const { X, w: W } = require('../../app/data-sets.js').hachemeister();
const sum = (x) => x.reduce((a, b) => a + b, 0);
const out = []; const P = (s = '') => { out.push(s); console.log(s); };
const f = (x, d = 1) => x.toFixed(d);
function solveMat(A, B) {
  const n = A.length, m = B[0].length, M = A.map((r, i) => [...r, ...B[i]]);
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]];
    for (let r = 0; r < n; r++) if (r !== c) { const g = M[r][c] / M[c][c]; for (let q = c; q < n + m; q++) M[r][q] -= g * M[c][q]; }
  }
  return M.map((r, i) => r.slice(n).map((v) => v / r[i]));
}
const solve = (A, b) => solveMat(A, b.map((v) => [v])).map((r) => r[0]);
const mv = (K, x) => K.map((r) => r.reduce((s, v, j) => s + v * x[j], 0));
const dot = (x, y) => x.reduce((s, v, i) => s + v * y[i], 0);
function blup(K, l) {
  const one = Array(K.length).fill(1), Kl = solve(K, l), K1 = solve(K, one), b = K1.map((v) => v / sum(K1));
  return Kl.map((v, i) => v + (1 - sum(Kl)) * b[i]);
}
const T_ = (A) => A[0].map((_, j) => A.map((r) => r[j]));
const mm = (A, B) => A.map((r) => B[0].map((_, j) => r.reduce((s, v, k) => s + v * B[k][j], 0)));
const J = X.length, TT = X[0].length;
const mse = (K, l, vy, d) => dot(d, mv(K, d)) - 2 * dot(d, l) + vy;

P('Article 3, Hachemeister held-out illustration (S182). AT FITTED MOMENTS: the fit on the first k quarters is taken as the truth for the model-based errors;');
P('this is an illustration, not a test (article 3 Conclusion, "Fitted moments"). Target: claim-weighted mean of the held-out quarters, per state.');
const S181 = [0.077, 0.092, 0.100, 0.092, 0.082];
for (const k of [4, 6, 8]) {
  const Xk = X.map((r) => r.slice(0, k)), Wk = W.map((r) => r.slice(0, k)), N = J * k, id = (j, t) => j * k + t;
  const fit = E.fitVC({ X: Xk, w: Wk }), { sigma2, rho, tau2 } = fit;
  const K = Array.from({ length: N }, () => Array(N).fill(0));
  for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) for (let t = 0; t < k; t++) {
    K[id(i, t)][id(j, t)] += (i === j ? 1 : rho) * Math.sqrt(sigma2[i] / Wk[i][t]) * Math.sqrt(sigma2[j] / Wk[j][t]);
    if (i === j) for (let s = 0; s < k; s++) K[id(i, s)][id(j, t)] += tau2;
  }
  const A = Array.from({ length: N }, () => Array(J).fill(0));
  for (let j = 0; j < J; j++) { const ws = sum(Wk[j]); for (let t = 0; t < k; t++) A[id(j, t)][j] = Wk[j][t] / ws; }
  const Kx = mm(mm(T_(A), K), A), x = X.slice().map((r, j) => r.slice(0, k)).flat();
  P(`\n== first ${k} quarters fitted, quarters ${k + 1}-${TT} held out: rho ${f(rho, 3)}, tau2 ${f(tau2, 0)}, sigma_j^2/1e6 ${sigma2.map((v) => f(v / 1e6, 1)).join(' ')} ==`);
  P('state  cell pred   means rule(fitVC)  model err cell   model err fitVC   price % fitVC rule (held-out target)  price % fitVC rule (level)  realized err^2 cell   means   (heldout mean)');
  let sumC = 0, sumM = 0, rC = 0, rM = 0, worstEq = 0;
  for (let j = 0; j < J; j++) {
    const l = Array(N).fill(0); for (let t = 0; t < k; t++) l[id(j, t)] = tau2;
    const hw = W[j].slice(k), hx = X[j].slice(k), Hs = sum(hw), Y = sum(hw.map((v, t) => v * hx[t])) / Hs;
    const vy = tau2 + sigma2[j] / Hs; // held-out noise: sum w^2 sigma^2/w / Hs^2
    const d = blup(K, l), lx = mm(T_(A), l.map((v) => [v])).map((r) => r[0]), c = blup(Kx, lx), dc = A.map((r) => dot(r, c));
    const pc = dot(d, x), pm = fit.rates[j], pb = dot(dc, x);
    const cr = fit.b.map((bi, i) => (1 - fit.z[j]) * bi + (i === j ? fit.z[j] : 0)), dr = A.map((r) => dot(r, cr));
    worstEq = Math.max(worstEq, Math.abs(dot(dr, x) - pm) / Math.abs(pm));
    const eC = mse(K, l, vy, d), eM = mse(K, l, vy, dr), eCl = mse(K, l, tau2, d), eB = mse(K, l, vy, dc);
    const diff = d.map((v, i) => dr[i] - v), quad = dot(diff, mv(K, diff));
    const dB = d.map((v, i) => dc[i] - v), quadB = dot(dB, mv(K, dB));
    sumC += eC; sumM += eM; rC += (Y - pc) ** 2; rM += (Y - pm) ** 2;
    P(`  ${j + 1}   ${f(pc, 0).padStart(8)} ${f(pm, 0).padStart(10)}   ${eC.toExponential(3).padStart(14)} ${eM.toExponential(3).padStart(14)}   ${f(100 * quad / eC, 4).padStart(10)}   ${f(100 * quad / eCl, 4).padStart(14)} (S181 ${S181[j]}; best rule on means: ${f(100 * quadB / eCl, 4)})   ${((Y - pc) ** 2).toExponential(2).padStart(10)} ${((Y - pm) ** 2).toExponential(2).padStart(10)}   ${f(Y, 0)}`);
  }
  if (worstEq > 1e-9) throw new Error(`fitVC rates are not the blend weights applied to the means: ${worstEq}`);
  P(`  all states: model error means/cell - 1 = ${f(100 * (sumM / sumC - 1), 4)} % ; realized squared error means/cell - 1 = ${f(100 * (rM / rC - 1), 2)} %  (sum over 5 states; cell ${rC.toExponential(3)}, means ${rM.toExponential(3)})`);
  P(`  (fitVC rates reproduced from z, b and the means to ${worstEq.toExponential(1)} relative.)`);
}
require('fs').writeFileSync(__dirname + '/article3-heldout.out.txt', out.join('\n') + '\n');
