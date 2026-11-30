// Exact check of Finding 55 (no simulation; linear algebra with given moments). Entities j = 1..J with entity means
// y_j = μ + x_jᵀδ + U_j + ε_j, covariate effects δ ~ (0, Γ), entity levels U_j ~ (0, τ²), noise ε_j ~ (0, σ²/w_j), all
// uncorrelated, μ fixed unknown. Target θ_j = μ + x_jᵀδ + U_j. Claims: (A) the joint BLUP of θ equals "tariff, then
// experience": ridge-GLS of y on [1, X] with weights 1/(τ² + σ²/w_j) and penalty δᵀΓ⁻¹δ, then each entity blended
// toward its tariff with Bühlmann's z_j = τ²/(τ² + σ²/w_j); (B) under Zellner's g-prior Γ = g·A⁻¹ (A = XᵀMX, M the
// GLS projection off the intercept) the ridge step is the plain GLS slope times γ = g/(1 + g); (C) E[δ̂ᵀAδ̂] = k(1 + g)
// for the plain GLS slope, so ĝ = χ²/k − 1 and γ̂ = 1 − k/χ² (Copas). Run: node studies/runs/two-level-exact.js
'use strict';
const sum = (a) => a.reduce((s, x) => s + x, 0);
const mm = (A, B) => A.map((r) => B[0].map((_, k) => sum(r.map((x, i) => x * B[i][k])))), tr = (A) => A[0].map((_, i) => A.map((r) => r[i]));
const add = (A, B, s = 1) => A.map((r, i) => r.map((x, k) => x + s * B[i][k])), mv = (A, v) => A.map((r) => sum(r.map((x, i) => x * v[i])));
const eye = (n) => Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, k) => +(i === k))), diag = (v) => v.map((x, i) => v.map((_, k) => (i === k ? x : 0)));
function inv(A) { const n = A.length, M = A.map((r, i) => [...r, ...eye(n)[i]]);
  for (let c = 0; c < n; c++) { let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r; [M[c], M[p]] = [M[p], M[c]];
    const d = M[c][c]; for (let k = 0; k < 2 * n; k++) M[c][k] /= d; for (let r = 0; r < n; r++) if (r !== c) { const f = M[r][c]; for (let k = 0; k < 2 * n; k++) M[r][k] -= f * M[c][k]; } }
  return M.map((r) => r.slice(n)); }
let seed = 7; const rnd = () => { seed = (seed * 16807) % 2147483647; return seed / 2147483647; };
let worst = { A: 0, B: 0, C: 0 }, ratio = { max: 1, at: null }, ratios = [];
for (let world = 0; world < 200; world++) {
  const J = 6 + Math.floor(rnd() * 10), k = 1 + Math.floor(rnd() * 3), tau2 = rnd() * 2, sig2 = 0.5 + rnd() * 3, g = rnd() * 3;
  const w = Array.from({ length: J }, () => 0.2 + rnd() * 5), Xs = Array.from({ length: J }, () => Array.from({ length: k }, () => rnd() * 2 - 1));
  const Dv = w.map((x) => tau2 + sig2 / x), Di = diag(Dv.map((x) => 1 / x)), one = Array(J).fill(1), s1 = sum(Dv.map((x) => 1 / x));
  const M = add(Di, mm(mv(Di, one).map((x) => [x]), [mv(Di, one)]).map((r) => r.map((x) => x / s1)), -1); // D⁻¹ − D⁻¹11ᵀD⁻¹/1ᵀD⁻¹1
  const A = mm(mm(tr(Xs), M), Xs), Gam = inv(A).map((r) => r.map((x) => g * x));
  const y = Array.from({ length: J }, () => rnd() * 4 - 2); // any data: the claims are identities in y
  // joint BLUP: V = XΓXᵀ + D, μ̂ GLS in V, θ̂ = 1μ̂ + (XΓXᵀ + τ²I)V⁻¹(y − 1μ̂)
  const XG = mm(mm(Xs, Gam), tr(Xs)), V = add(XG, diag(Dv)), Vi = inv(V), mu = sum(mv(Vi, y)) / sum(mv(Vi, one));
  const r = y.map((x) => x - mu), blup = mv(add(XG, eye(J).map((row) => row.map((x) => x * tau2))), mv(Vi, r)).map((x) => x + mu);
  // sequential: plain GLS slope in D, times γ = g/(1+g); intercept balanced in D-weights; then z_j toward the tariff
  const dG = mv(inv(A), mv(mm(tr(Xs), M), y)), gam = g / (1 + g), dR = dG.map((x) => gam * x);
  const lin = Xs.map((x) => sum(x.map((v, a) => v * dR[a]))), mu2 = sum(y.map((v, j) => (v - lin[j]) / Dv[j])) / s1;
  const seq = y.map((v, j) => { const m = mu2 + lin[j], z = tau2 / Dv[j]; return m + z * (v - m); });
  worst.A = Math.max(worst.A, ...blup.map((x, j) => Math.abs(x - seq[j])));
  // (B) ridge normal equations with Γ⁻¹: (A + Γ⁻¹)δ = XᵀMy
  const dRidge = mv(inv(add(A, inv(Gam))), mv(mm(tr(Xs), M), y)); worst.B = Math.max(worst.B, ...dRidge.map((x, a) => Math.abs(x - dR[a])));
  // (C) E[δ̂ᵀAδ̂] = tr(A·Cov δ̂), Cov δ̂ = A⁻¹XᵀM·V·MXA⁻¹ (V the marginal covariance of y)
  const L = mm(inv(A), mm(tr(Xs), M)), Cd = mm(mm(L, V), tr(L)), Echi = sum(mm(A, Cd).map((row, i) => row[i]));
  worst.C = Math.max(worst.C, Math.abs(Echi - k * (1 + g)));
  // (D) the same two steps with the tariff fitted in volume weights w (as a GLM does) instead of 1/(τ² + σ²/w), and the
  // same γ: exact MSE of the linear rule against the BLUP's. Rules are matrices L (θ̂ = Ly) with L1 = 1.
  const rule = (wt) => { const Wd = diag(wt), sw = sum(wt), Mw = add(Wd, mm(wt.map((x) => [x]), [wt]).map((r2) => r2.map((x) => x / sw)), -1);
    const Lb = mm(inv(mm(mm(tr(Xs), Mw), Xs)), mm(tr(Xs), Mw)).map((r2) => r2.map((x) => gam * x)); // slope rule
    const Lm = mm(Xs, Lb), I = eye(J), T0 = Lm.map((r2, j) => r2.map((x, i) => x + (wt[i] - sum(Lm.map((q, l) => wt[l] * q[i]))) / sw)); // tariff incl. balanced intercept
    return T0.map((r2, j) => r2.map((x, i) => x + (tau2 / Dv[j]) * (I[j][i] - x))); };
  const Ctheta = add(XG, eye(J).map((row) => row.map((x) => x * tau2))); // Cov(θ, y) = Var θ
  const mse2 = (Lr) => { let t = 0; const LV = mm(Lr, V), LC = mm(Lr, Ctheta); for (let i = 0; i < J; i++) t += sum(LV[i].map((x, l) => x * Lr[i][l])) - 2 * LC[i][i] + Ctheta[i][i]; return t; };
  const mB = mse2(rule(Dv.map((x) => 1 / x))), mV = mse2(rule(w)); ratios.push(mV / mB);
  if (mV / mB > ratio.max) ratio = { max: mV / mB, at: { J, k, tau2: +tau2.toFixed(2), sig2: +sig2.toFixed(2), g: +g.toFixed(2), wSpread: +(Math.max(...w) / Math.min(...w)).toFixed(1) } };
}
const srt = ratios.sort((a, b) => a - b);
console.log(`200 random worlds (J 6–15, k 1–3): max |joint BLUP − tariff-then-blend| ${worst.A.toExponential(1)}; max |ridge − γ·GLS| ${worst.B.toExponential(1)}; max |E χ² − k(1 + g)| ${worst.C.toExponential(1)}`);
console.log(`(D) tariff in volume weights, then the same blend: MSE / BLUP's MSE median ${srt[100].toFixed(3)}, 90% ${srt[180].toFixed(3)}, max ${ratio.max.toFixed(3)} at ${JSON.stringify(ratio.at)}; never below 1: ${srt[0] >= 1 - 1e-12}`);
