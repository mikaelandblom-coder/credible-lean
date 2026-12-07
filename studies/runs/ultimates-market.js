// S139. A market factor (common to companies, by accident year) with a local level or local linear trend in the pricing BLUP
// (PLAN-ultimates U5, target T7 follow-up; S138, Finding 89).
//
// Model. Chain-ladder loss ratios L_{r,s} (company r = 1..R, accident year s = 1..J, volume V = w p):
//     L_{r,s} = x_s' beta + Theta_r + g_s + delta_{r,s} + eps_{r,s},
//   Theta_r ~ (0, tau2) the company level, delta ~ (0, nu2) iid year shock, eps ~ (0, s2 / V_{r,s}) the noise (Finding 89: exact for CL),
//   g_s the MARKET factor, common to all companies, with g_0 = 0 and
//     local level  g_s = g_{s-1} + eta_s,                     Var eta = q_eta          (x_s = 1)
//     local trend  g_s = g_{s-1} + b_{s-1} + eta_s, b_s = b_{s-1} + zeta_s, Var zeta = q_zeta   (x_s = (1, s): the initial slope is a fixed effect)
//   so Cov(g_s, g_t) = q_eta min(s,t) + q_zeta sum_{u<=s, u'<=t} min(u-1, u'-1) =: G(s,t), the initial level and slope diffuse (GLS).
//   Target: next year's level Y_r = x_{J+1}' beta + Theta_r + g_{J+1} + delta_{r,J+1}.
//   Price = the Core BLUP with unknown fixed effects (universal kriging): x_{J+1}' beta-hat + l_r' K^-1 (L - X beta-hat),
//     K = tau2 (I_R (x) 11') + (11'_R (x) G) + nu2 I + diag(s2 / V),   l_r = tau2 (e_r (x) 1) + (1_R (x) G(., J+1)),
//   computed with Woodbury on the Kronecker structure (K^-1 through J x J matrices only).
// Fit (no hand-set number). Two stages, both from the triangles:
//   (1) company part: the exchangeable fit (S137 fitHier: nu2, s2, tau2) on L - g-hat, where g-hat_s = the precision-weighted
//       cross-section mean of year s (Theta cancels up to a constant, absorbed by the intercept); two passes;
//   (2) market part: (q_eta, q_zeta) by REML on the series g-hat_1..J with its sampling variance h_s = 1 / sum_r 1/(nu2 + s2/V_rs)
//       known from (1) and the fixed effects of the model (level: 1; trend: 1, s); grid search on a log scale (0 included).
// Treatments (prices of the next accident year's level):
//   cl      S137's exchangeable CL w·p (no market term)               ar     S138's fitted AR(1) year persistence phi-hat
//   last0   S138's calLast0: exchangeable fit on L - g-hat, plus the last market level g-hat_J
//   mkL     joint BLUP, fitted local level (T7 follow-up)             mkT    joint BLUP, fitted local linear trend
//   (both with the pooled pattern's error in K: Cov(log p-hat_s, log p-hat_t) from Mack's link-ratio variances, common to all companies of a
//    year, so it looks like a market move in the young years;  mkT0 = mkT without it)
//   mkLar   mkL plus a company-level AR(1) year effect (phi-hat by S138's variogram fit on L - g-hat): market and company persistence together
//   mkTrue  joint BLUP with the true variance parameters, right family (level / trend worlds; none: G = 0)
//   gKnown  floor: the company part fitted, the market path g_1..J+1 known (what no forecast of g can beat)
// World (A''). S137's world A (tau = 0.1, m = 1, nu = 0.15 iid year shock, w = 1, cells U y_a + sqrt(s2 y_a) z, pooled CL pattern)
//   plus a market g_s added to every company's level U_{r,s}. Market worlds (s = 1..J+1, a fresh path per draw):
//   none    g = 0
//   level   random walk, sd 0.05 per year
//   trend   random initial slope N(0, 0.02^2), slope random walk sd 0.01, level noise sd 0.02 (an integrated random walk)
//   cycle   0.10 sin(2 pi s / 8 + U(0, 2 pi))  (an underwriting cycle, period 8 years, random phase: turns at random times)
//   turn    falls 2 points a year (plus a random walk sd 0.01) for s = 1..J, then the next year rebounds by +8 points
//           (the CAS paid path, cut 9, has a turn of this size)
// CAS (B): S138's hold-out (workers' comp, cuts c = 6..9 at lag 6, c = 8, 9 at lag 8, paid and incurred, premium-weighted MSE).
// Run: node studies/runs/ultimates-market.js [draws]   (default 400)
'use strict';
const fs = require('fs'), path = require('path');
const DS = require('../../app/data-sets.js');
const U = require('./ultimates-pricing.js');
const { fitAR, priceAR } = require('./ultimates-persist.js');
const { fitHier, treatments, chainPattern, rng, PAT } = U;

const mean = (a) => { let t = 0; for (const v of a) t += v; return t / a.length; };
const median = (a) => { const v = Array.from(a).filter(Number.isFinite).sort((x, y) => x - y); return v.length ? v[Math.floor(v.length / 2)] : NaN; };

// ----------------------------------------------------------------------------------------------- small dense linear algebra
function chol(A) {
  const n = A.length, L = Array.from({ length: n }, () => new Float64Array(n));
  for (let i = 0; i < n; i++) for (let j = 0; j <= i; j++) {
    let s = A[i][j]; for (let k = 0; k < j; k++) s -= L[i][k] * L[j][k];
    if (i === j) { if (!(s > 0)) return null; L[i][i] = Math.sqrt(s); } else L[i][j] = s / L[j][j];
  }
  return L;
}
function cholSolve(L, b) {
  const n = b.length, y = new Float64Array(n), x = new Float64Array(n);
  for (let i = 0; i < n; i++) { let s = b[i]; for (let k = 0; k < i; k++) s -= L[i][k] * y[k]; y[i] = s / L[i][i]; }
  for (let i = n - 1; i >= 0; i--) { let s = y[i]; for (let k = i + 1; k < n; k++) s -= L[k][i] * x[k]; x[i] = s / L[i][i]; }
  return x;
}
function solve(A, b) {   // general (pivoted Gauss), small
  const n = b.length, M = A.map((r, i) => Array.from(r).concat([b[i]]));
  for (let c = 0; c < n; c++) {
    let q = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[q][c])) q = r;
    [M[c], M[q]] = [M[q], M[c]];
    for (let r = c + 1; r < n; r++) { const f = M[r][c] / M[c][c]; if (f) for (let k = c; k <= n; k++) M[r][k] -= f * M[c][k]; }
  }
  const x = new Array(n);
  for (let r = n - 1; r >= 0; r--) { let t = M[r][n]; for (let k = r + 1; k < n; k++) t -= M[r][k] * x[k]; x[r] = t / M[r][r]; }
  return x;
}

// ----------------------------------------------------------------------------------------------- pattern error (Mack)
/** Relative variances v_k = Var(f-hat_k) / f-hat_k^2 of the pooled link ratios (Mack 1993: sigma_k^2 = sum C (F - f)^2 / (n - 1), Var f-hat = sigma_k^2 / sum C).
 *  C: cumulative rows, a[i]: last seen age index of row i, n: number of ages. */
function linkVar(C, a, n) {
  const vk = new Array(n - 1).fill(0);
  for (let k = 0; k < n - 1; k++) {
    let N = 0, D = 0, cnt = 0; for (let i = 0; i < C.length; i++) if (a[i] >= k + 1 && C[i][k] > 0) { N += C[i][k + 1]; D += C[i][k]; cnt++; }
    if (cnt < 2 || !(D > 0)) { vk[k] = k > 0 ? vk[k - 1] : 0; continue; }
    const f = N / D; let S = 0; for (let i = 0; i < C.length; i++) if (a[i] >= k + 1 && C[i][k] > 0) S += C[i][k] * (C[i][k + 1] / C[i][k] - f) ** 2;
    vk[k] = S / (cnt - 1) / D / (f * f);
  }
  return vk;
}

// ----------------------------------------------------------------------------------------------- market covariance
/** Unit covariances (n = J+1 times 1..n): level min(s,t); trend sum_{u<=s,u'<=t} min(u-1,u'-1). */
function unitG(n) {
  const Ge = [], Gz = [];
  for (let s = 1; s <= n; s++) {
    Ge.push([]); Gz.push([]);
    for (let t = 1; t <= n; t++) { Ge[s - 1].push(Math.min(s, t)); let z = 0; for (let u = 1; u <= s; u++) for (let v = 1; v <= t; v++) z += Math.min(u - 1, v - 1); Gz[s - 1].push(z); }
  }
  return { Ge, Gz };
}
const xRow = (s, trend) => (trend ? [1, s] : [1]);   // s = 1..J+1

/** REML (-2 log restricted likelihood, up to a constant) of y (length J) with V = qe Ge + qz Gz + diag(h), fixed effects xRow. */
function reml(y, h, qe, qz, UG, trend, Cp) {
  const J = y.length, V = Array.from({ length: J }, (_, i) => Array.from({ length: J }, (_, j) => qe * UG.Ge[i][j] + qz * UG.Gz[i][j] + (i === j ? h[i] : 0) + (Cp ? Cp[i][j] : 0)));
  const L = chol(V); if (!L) return Infinity;
  const X = Array.from({ length: J }, (_, i) => xRow(i + 1, trend)), p = X[0].length;
  const Vy = cholSolve(L, y), VX = Array.from({ length: p }, (_, k) => cholSolve(L, X.map((r) => r[k])));
  const A = Array.from({ length: p }, (_, a) => Array.from({ length: p }, (_, b) => X.reduce((t, r, i) => t + r[a] * VX[b][i], 0)));
  const bvec = Array.from({ length: p }, (_, a) => X.reduce((t, r, i) => t + r[a] * Vy[i], 0));
  const LA = chol(A); if (!LA) return Infinity;
  const beta = cholSolve(LA, bvec);
  let q = 0; for (let i = 0; i < J; i++) q += y[i] * Vy[i]; for (let a = 0; a < p; a++) q -= beta[a] * bvec[a];
  let ld = 0; for (let i = 0; i < J; i++) ld += 2 * Math.log(L[i][i]); for (let a = 0; a < p; a++) ld += 2 * Math.log(LA[a][a]);
  return ld + q;
}
/** Fit (qe, qz) by REML on a log grid (0 included), then one finer pass around the best point. */
function fitMarketVar(y, h, trend, UG, Cp) {
  const J = y.length; let S = 0; for (let i = 1; i < J; i++) S += (y[i] - y[i - 1]) ** 2; S = Math.max(S / (J - 1), 1e-8);
  const grid = (lo, hi, k) => [0].concat(Array.from({ length: k }, (_, i) => S * 2 ** (lo + (hi - lo) * i / (k - 1))));
  const ge = grid(-12, 3, 31), gz = trend ? grid(-14, 1, 16) : [0];
  let best = Infinity, be = 0, bz = 0;
  for (const qe of ge) for (const qz of gz) { const v = reml(y, h, qe, qz, UG, trend, Cp); if (v < best) { best = v; be = qe; bz = qz; } }
  // refine: multiplicative steps around (be, bz)
  for (const f of [2 ** 0.25, 2 ** 0.125]) {
    let moved = true;
    for (let it = 0; it < 8 && moved; it++) {
      moved = false;
      for (const [de, dz] of [[f, 1], [1 / f, 1], [1, f], [1, 1 / f]]) {
        const qe = be * de, qz = trend ? bz * dz : 0; if (qe === be && qz === bz) continue;
        const v = reml(y, h, qe, qz, UG, trend, Cp); if (v < best - 1e-12) { best = v; be = qe; bz = qz; moved = true; }
      }
    }
  }
  return { qe: be, qz: bz };
}

// ----------------------------------------------------------------------------------------------- the joint BLUP
/** Universal-kriging BLUP of every company's next-year level. L, V: R x J. P = { tau2, nu2, s2, G ((J+1)x(J+1)), trend, Cpat (J x J, optional), phi (company AR(1), optional) }.
 *  Cpat: the pooled pattern's error, common to all companies of a year (Cov of log p-hat, times the level squared): enters the history block of K
 *  as a market-like term, but not the cross-covariance with next year. */
function priceMarket(L, V, P) {
  const R = L.length, J = L[0].length, { tau2, nu2, s2, G, trend } = P;
  const phi = P.phi || 0, d = V.map((row) => row.map((v) => nu2 * (phi ? 0 : 1) + s2 / v));
  // A_r = tau2 11' + nu2 Phi(phi) + diag(s2 / V_r)  (phi = 0: Phi = I, inverse by Sherman-Morrison; else dense)
  const Ad = phi ? V.map((_, r) => { const A = Array.from({ length: J }, (_, i) => Array.from({ length: J }, (_, j) => tau2 + nu2 * phi ** Math.abs(i - j) + (i === j ? s2 / V[r][i] : 0))); return chol(A); }) : null;
  const Ainv = (r, z) => {   // A_r^-1 z
    if (phi) return Array.from(cholSolve(Ad[r], z));
    let S = 0, T = 0; for (let s = 0; s < J; s++) { S += 1 / d[r][s]; T += z[s] / d[r][s]; }
    const c = tau2 * T / (1 + tau2 * S); return z.map((v, s) => (v - c) / d[r][s]);
  };
  // S = sum_r A_r^-1 (J x J)
  const Sm = Array.from({ length: J }, () => new Float64Array(J));
  for (let r = 0; r < R; r++) for (let j = 0; j < J; j++) { const col = Ainv(r, Array.from({ length: J }, (_, i) => (i === j ? 1 : 0))); for (let i = 0; i < J; i++) Sm[i][j] += col[i]; }
  const Gh = Array.from({ length: J }, (_, i) => Array.from({ length: J }, (_, j) => G[i][j] + (P.Cpat ? P.Cpat[i][j] : 0)));
  const M = Array.from({ length: J }, (_, i) => Array.from({ length: J }, (_, j) => (i === j ? 1 : 0) + Gh[i].reduce((t, g, k) => t + g * Sm[k][j], 0)));
  const Kinv = (Z) => {    // Z: R x J -> K^-1 Z
    const W = Z.map((z, r) => Ainv(r, z)), u = new Array(J).fill(0);
    for (const w of W) for (let s = 0; s < J; s++) u[s] += w[s];
    const Gu = Gh.map((row) => row.reduce((t, g, k) => t + g * u[k], 0)), c = solve(M, Gu);
    return W.map((w, r) => { const ac = Ainv(r, c); return w.map((v, s) => v - ac[s]); });
  };
  const p = trend ? 2 : 1, Xc = Array.from({ length: p }, (_, k) => L.map(() => Array.from({ length: J }, (_, s) => xRow(s + 1, trend)[k])));
  const KX = Xc.map(Kinv), KL = Kinv(L);
  const dot = (A, B) => { let t = 0; for (let r = 0; r < R; r++) for (let s = 0; s < J; s++) t += A[r][s] * B[r][s]; return t; };
  const A = Array.from({ length: p }, (_, a) => Array.from({ length: p }, (_, b) => dot(Xc[a], KX[b]))), bv = Array.from({ length: p }, (_, a) => dot(Xc[a], KL));
  const beta = solve(A, bv);
  const Z = KL.map((row, r) => row.map((v, s) => v - KX.reduce((t, kx, k) => t + beta[k] * kx[r][s], 0)));   // K^-1 (L - X beta)
  const gNext = new Array(J).fill(0); for (let s = 0; s < J; s++) gNext[s] = G[s][J];
  let mk = 0; for (let r = 0; r < R; r++) for (let s = 0; s < J; s++) mk += gNext[s] * Z[r][s];
  const x0 = xRow(J + 1, trend), fixed = x0.reduce((t, x, k) => t + x * beta[k], 0);
  const lc = Array.from({ length: J }, (_, s) => tau2 + (phi ? nu2 * phi ** (J - s) : 0));
  return { prices: Z.map((z) => fixed + mk + z.reduce((a, v, s) => a + lc[s] * v, 0)), beta, mk };
}

/** Two-stage fit and price. trend: false (local level) or true (local linear trend). pat = { ages (per year), vk (relative variance of each
 *  pooled link ratio, Mack) } adds the pattern error (null: ignore it). companyAR: also fit an AR(1) company year effect (S138's variogram fit on
 *  L - g-hat) and use it in K. Returns prices and the fitted parameters. */
function fitMarket(L, V, trend, pat, companyAR) {
  const R = L.length, J = L[0].length, UG = unitG(J + 1);
  let gh = Array.from({ length: J }, (_, s) => mean(L.map((row) => row[s]))), F = null, h = null;
  for (let pass = 0; pass < 2; pass++) {
    F = fitHier(L.map((row) => row.map((v, s) => v - gh[s])), V);
    const prec = V.map((row) => row.map((v) => 1 / (F.nu2 + F.s2 / v)));
    h = Array.from({ length: J }, (_, s) => 1 / prec.reduce((t, row) => t + row[s], 0));
    gh = Array.from({ length: J }, (_, s) => prec.reduce((t, row, r) => t + row[s] * L[r][s], 0) * h[s]);
  }
  // pattern error: Cov(log p-hat_s, log p-hat_t) = sum of the relative link-ratio variances from max(age_s, age_t) on, times the level squared
  let Cpat = null;
  if (pat) { const lv = mean(gh) ** 2; Cpat = pat.ages.map((a) => pat.ages.map((b) => { let t = 0; for (let k = Math.max(a, b); k < pat.vk.length; k++) t += pat.vk[k]; return lv * t; })); }
  const q = fitMarketVar(gh, h, trend, UG, Cpat);
  const G = UG.Ge.map((row, i) => row.map((g, j) => q.qe * g + q.qz * UG.Gz[i][j]));
  if (companyAR) F = fitAR(L.map((row) => row.map((v, s) => v - gh[s])), V, null);   // company persistence phi-hat on the market-free part
  const res = priceMarket(L, V, { tau2: F.tau2, nu2: F.nu2, s2: F.s2, G, trend, Cpat, phi: companyAR ? F.phi : 0 });
  return { prices: res.prices, F, q, gh, h, mk: res.mk, beta: res.beta, phi: companyAR ? F.phi : 0 };
}

/** S138's calLast0: exchangeable on L - g-hat (precision-weighted), plus the last market level. Also the market-known floor. */
function last0(L, V, gKnown) {
  const J = L[0].length;
  const gm = Array.from({ length: J }, (_, s) => { let a = 0, b = 0; for (let i = 0; i < L.length; i++) { a += V[i][s] * L[i][s]; b += V[i][s]; } return a / b; });
  const gbar = mean(gm), g = gKnown ? gKnown.slice(0, J) : gm.map((v) => v - gbar), gNext = gKnown ? gKnown[J] : g[J - 1];
  const Lt = L.map((row) => row.map((v, s) => v - g[s])), F = fitAR(Lt, V, 0);
  return Lt.map((Lr, i) => priceAR(Lr, V[i], F) + gNext);
}

// ----------------------------------------------------------------------------------------------- world A''
const TREAT = ['cl', 'ar', 'last0', 'mkL', 'mkLar', 'mkT', 'mkT0', 'mkTrue', 'gKnown'];
const LABEL = { cl: 'CL w·p exchangeable', ar: 'AR phi-hat (S138)', last0: 'L-g, + last g (S138)', mkL: 'market local level', mkLar: 'level + company phi-hat', mkT: 'market local trend', mkT0: 'trend, no pattern err', mkTrue: 'market, true params', gKnown: 'floor: market known' };

function marketPath(world, n, r) {
  const g = new Array(n).fill(0);
  if (world === 'level') { let x = 0; for (let s = 0; s < n; s++) { x += 0.05 * r.n(); g[s] = x; } }
  else if (world === 'trend') { let x = 0, b = 0.02 * r.n(); for (let s = 0; s < n; s++) { x += b + 0.02 * r.n(); g[s] = x; b += 0.01 * r.n(); } }
  else if (world === 'cycle') { const ph = 2 * Math.PI * r.u(); for (let s = 0; s < n; s++) g[s] = 0.10 * Math.sin(2 * Math.PI * (s + 1) / 8 + ph); }
  else if (world === 'turn') { let x = 0; for (let s = 0; s < n - 1; s++) { x += 0.01 * r.n(); g[s] = -0.02 * s + x; } g[n - 1] = g[n - 2] + 0.08; }
  return g;
}

function simulate(cfg) {
  const { pat, kappa, world, R, draws, seed } = cfg, p = PAT[pat], J = p.length, tau = 0.1, tau2 = tau * tau, s2 = kappa * tau2, m = 1, nu = 0.15;
  const P = p.slice().reverse(), y = P.map((v, a) => v - (a ? P[a - 1] : 0)), r = rng(seed), UG = unitG(J + 1);
  const age = Array.from({ length: J }, (_, s) => J - 1 - s), w = Array.from({ length: R }, () => new Array(J).fill(1));
  const mse = Object.fromEntries(TREAT.map((t) => [t, new Float64Array(draws)])), diag = { qe: [], qz: [], qeL: [], phiA: [], mkErr: { mkL: [], mkT: [], cl: [] } };
  const trueQ = world === 'level' ? { qe: 0.05 ** 2, qz: 0, trend: false } : world === 'trend' ? { qe: 0.02 ** 2, qz: 0.01 ** 2, trend: true } : world === 'none' ? { qe: 0, qz: 0, trend: false } : null;
  for (let d = 0; d < draws; d++) {
    const g = marketPath(world, J + 1, r), Yv = [], C = [], x = [];
    for (let i = 0; i < R; i++) {
      const th = m + tau * r.n(), rows = [], xr = [];
      for (let s = 0; s < J; s++) {
        const Uu = th + g[s] + nu * r.n(), row = []; let c = 0;
        for (let a = 0; a <= age[s]; a++) { c += Uu * y[a] + Math.sqrt(s2 * y[a]) * r.n(); row.push(c); }
        rows.push(row); xr.push(c);
      }
      Yv.push(th + g[J] + nu * r.n()); C.push(rows); x.push(xr);
    }
    const flat = [], fa = []; for (let i = 0; i < R; i++) for (let s = 0; s < J; s++) { flat.push(C[i][s]); fa.push(age[s]); }
    const Pp = chainPattern(flat, fa, p[0], J), php = age.map((a) => Pp[a]);
    const L = x.map((row) => row.map((v, s) => v / php[s])), V = L.map(() => php);
    const tr = treatments(x, Array.from({ length: R }, () => php), w, null, m);
    const pat = { ages: age, vk: linkVar(flat, fa, J) };
    const Fa = fitAR(L, V, null), FL = fitMarket(L, V, false, pat), FT = fitMarket(L, V, true, pat), FT0 = fitMarket(L, V, true, null), FLa = fitMarket(L, V, false, pat, true);
    const pr = { mkLar: FLa.prices, cl: tr.out.cl, ar: L.map((Lr) => priceAR(Lr, php, Fa)), last0: last0(L, V, null), mkL: FL.prices, mkT: FT.prices, mkT0: FT0.prices, gKnown: last0(L, V, g) };
    if (trueQ) {
      const G = UG.Ge.map((row, i) => row.map((v, j) => trueQ.qe * v + trueQ.qz * UG.Gz[i][j]));
      // true company variances (the CL noise s2 / (w p) with the estimated pattern as volume)
      pr.mkTrue = priceMarket(L, V, { tau2, nu2: nu * nu, s2, G, trend: trueQ.trend }).prices;
    } else pr.mkTrue = pr.cl.map(() => NaN);
    for (const t of TREAT) { let e = 0; for (let i = 0; i < R; i++) e += (pr[t][i] - Yv[i]) ** 2; mse[t][d] = e / R; }
    diag.qe.push(FT.q.qe); diag.qz.push(FT.q.qz); diag.qeL.push(FL.q.qe); diag.phiA.push(FLa.phi);
    // the market part of the error: the mean error over companies (common to all)
    for (const t of ['mkL', 'mkT', 'cl']) diag.mkErr[t].push(mean(pr[t].map((v, i) => v - Yv[i])));
  }
  return { mse, diag, cfg, J };
}

function ratio(t, b) {
  const mt = mean(t), mb = mean(b), n = t.length; let v = 0;
  for (let i = 0; i < n; i++) { const dd = t[i] - (mt / mb) * b[i]; v += dd * dd; }
  return { r: mt / mb, se: Math.sqrt(v / (n - 1) / n) / mb };
}

function reportSim(res) {
  const { mse, diag, cfg } = res, base = mse.cl;
  console.log(`\n== ${cfg.world} | ${cfg.pat} | kappa ${cfg.kappa} | R ${cfg.R} | ${cfg.draws} draws | CL MSE ${(mean(base) * 1e3).toFixed(2)}e-3 ==`);
  console.log('treatment              | MSE x1e3 | ratio to CL (se)');
  for (const t of TREAT) {
    if (!Number.isFinite(mean(mse[t]))) continue;
    const q = ratio(mse[t], base);
    console.log(`${LABEL[t].padEnd(23)}| ${(mean(mse[t]) * 1e3).toFixed(2).padStart(8)} | ${q.r.toFixed(2)} (${q.se.toFixed(2)})`);
  }
  const ms = (a) => (1e3 * mean(a.map((v) => v * v))).toFixed(2);
  console.log(`fit: level model q_eta-hat median ${median(diag.qeL).toExponential(1)} (0 in ${(100 * diag.qeL.filter((v) => v === 0).length / diag.qeL.length).toFixed(0)}%); trend model q_eta ${median(diag.qe).toExponential(1)}, q_zeta ${median(diag.qz).toExponential(1)} (q_zeta = 0 in ${(100 * diag.qz.filter((v) => v === 0).length / diag.qz.length).toFixed(0)}%); company phi-hat (mkLar) median ${median(diag.phiA).toFixed(2)}; mean-over-companies error squared x1e3: cl ${ms(diag.mkErr.cl)} mkL ${ms(diag.mkErr.mkL)} mkT ${ms(diag.mkErr.mkT)}`);
}

// ----------------------------------------------------------------------------------------------- world B: CAS
const CT = ['cl', 'ar', 'last0', 'mkL', 'mkLar', 'mkT', 'mkT0'];
function casHoldout(ds, measure, Lf, cuts) {
  const cos = DS.usable(ds), rows = [], acc = [];
  for (const c of cuts) {
    const use = [];
    for (const co of cos) {
      let ok = co.prem.slice(0, c + 1).every((v) => v > 0) && co[measure][c][Lf - 1] > 0;
      for (let s = 0; s < c && ok; s++) for (let a = 0; a <= Math.min(c - 1 - s, Lf - 1); a++) if (!(co[measure][s][a] > 0)) ok = false;
      if (ok) use.push(co);
    }
    const ages = Array.from({ length: c }, (_, s) => Math.min(c - 1 - s, Lf - 1));
    const flat = [], fa = []; for (const co of use) for (let s = 0; s < c; s++) { flat.push(co[measure][s].slice(0, Lf)); fa.push(ages[s]); }
    const Pp = chainPattern(flat, fa, 1, Lf), ph = ages.map((a) => Pp[a]);
    const x = use.map((co) => ages.map((a, s) => co[measure][s][a])), w = use.map((co) => co.prem.slice(0, c));
    const tr = treatments(x, use.map(() => ph), w, null, null);
    const L = x.map((row, i) => row.map((v, s) => v / (w[i][s] * ph[s]))), V = w.map((row) => row.map((v, s) => v * ph[s]));
    const pat = { ages, vk: linkVar(flat, fa, Lf) };
    const Fa = fitAR(L, V, null), FL = fitMarket(L, V, false, pat), FT = fitMarket(L, V, true, pat), FT0 = fitMarket(L, V, true, null), FLa = fitMarket(L, V, false, pat, true);
    const prices = { mkLar: FLa.prices, cl: tr.out.cl, ar: L.map((Lr, i) => priceAR(Lr, V[i], Fa)), last0: last0(L, V, null), mkL: FL.prices, mkT: FT.prices, mkT0: FT0.prices };
    const target = use.map((co) => co[measure][c][Lf - 1] / co.prem[c]), wt = use.map((co) => co.prem[c]), wsum = wt.reduce((a, b) => a + b, 0);
    const err = Object.fromEntries(CT.map((t) => [t, prices[t].map((v, i) => (v - target[i]) ** 2)]));
    const wm = (e) => e.reduce((t, v, i) => t + wt[i] * v, 0) / wsum;
    const bias = Object.fromEntries(CT.map((t) => [t, prices[t].reduce((a, v, i) => a + wt[i] * (v - target[i]), 0) / wsum]));
    // market series g-hat (precision weights of the level fit) and its forecast by each model
    const tgt = wm(target);
    rows.push({ c, n: use.length, FL, FT, FLa, mse: Object.fromEntries(CT.map((t) => [t, wm(err[t])])), bias, tgt });
    use.forEach((_, i) => acc.push(Object.fromEntries(CT.map((t) => [t, err[t][i] * wt[i] / wsum / cuts.length]))));
  }
  console.log(`\n== CAS workers' comp, ${DS.MEASURES[measure].toLowerCase()}, ultimate := lag ${Lf}; price accident year c+1 from years 1..c; premium-weighted MSE x 1e3 ==`);
  console.log('c  n  | ' + CT.map((t) => LABEL[t].slice(0, 14).padEnd(14)).join(' ') + ' | level: sd_eta  | trend: sd_eta sd_zeta | company phi-hat (mkLar)');
  for (const r of rows) console.log(`${r.c}  ${r.n} | ` + CT.map((t) => (r.mse[t] * 1e3).toFixed(2).padStart(14)).join(' ') + ` | ${Math.sqrt(r.FL.q.qe).toFixed(3).padStart(6)}         | ${Math.sqrt(r.FT.q.qe).toFixed(3)}  ${Math.sqrt(r.FT.q.qz).toFixed(3)}        | ${r.FLa.phi.toFixed(2)}`);
  console.log('market series g-hat (precision-weighted cross-section mean, x1e2) and the premium-weighted mean target (x1e2); mean error (bias, x1e2) by treatment:');
  for (const r of rows) console.log(`${r.c}  g-hat = [${r.FL.gh.map((v) => (100 * v).toFixed(1)).join(' ')}]  target ${(100 * r.tgt).toFixed(1)}  bias ` + CT.map((t) => `${t} ${(100 * r.bias[t]).toFixed(1)}`).join('  '));
  const tot = {};
  for (const t of CT) tot[t] = acc.reduce((a, q) => a + q[t], 0);
  const pair = (t, b) => { const d = acc.map((q) => q[t] - q[b]), D = d.reduce((a, v) => a + v, 0); const n = d.length; let v = 0; for (const x of d) v += (x - D / n) ** 2; return { D, se: Math.sqrt(v * n / (n - 1)) }; };
  console.log('all cuts (equal weight per cut): MSE x1e3, vs CL w·p and vs AR phi-hat (± paired se over company-cuts):');
  for (const t of CT) { const a = pair(t, 'cl'), b = pair(t, 'ar'); console.log(`  ${LABEL[t].padEnd(22)} ${(tot[t] * 1e3).toFixed(2).padStart(6)}   vs CL ${(a.D * 1e3).toFixed(2).padStart(6)} ± ${(a.se * 1e3).toFixed(2)}   vs AR ${(b.D * 1e3).toFixed(2).padStart(6)} ± ${(b.se * 1e3).toFixed(2)}`); }
  return { rows, tot };
}

// ----------------------------------------------------------------------------------------------- main
module.exports = { fitMarket, priceMarket, unitG, reml, fitMarketVar, marketPath };
if (require.main !== module) return;
const draws = +(process.argv[2] || 400), only = process.argv[3];
console.log('S139: a market factor (local level / local linear trend, fitted by REML) in the pricing BLUP. Ratios = MSE of the next year\'s level price / MSE of exchangeable CL w·p (S137).');
console.log('Treatments: ' + TREAT.map((t) => `${t} = ${LABEL[t]}`).join('; ') + '.');
if (!only || only === 'sim') {
  console.log('\n######## (1) Monte Carlo, R = 20 companies, nu = 0.15, tau = 0.1, market worlds ########');
  let seed = 900;
  for (const world of ['none', 'level', 'trend', 'cycle', 'turn']) for (const pat of ['incurred 10', 'paid 10']) for (const kappa of [1, 3]) reportSim(simulate({ pat, kappa, world, R: 20, draws, seed: seed++ }));
}
if (!only || only === 'cas') {
  console.log('\n######## (2) CAS Schedule P workers\' comp hold-out (as S138) ########');
  const ds = DS.casParse(fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8'));
  for (const measure of ['paid', 'incur']) { casHoldout(ds, measure, 6, [6, 7, 8, 9]); casHoldout(ds, measure, 8, [8, 9]); }
}
