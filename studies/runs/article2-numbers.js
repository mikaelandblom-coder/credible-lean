// Article 2 (paper/journal/SERIES.md row 2: unbiased estimators, repair, the price of fitting), evidence study S180.
// Raw period data X_jt = m + u_j + e_jt, J = 6 cohorts, T = 6 periods, UNEQUAL histories (cohort j is observed from period
// start_j on), UNEQUAL volumes w_jt (cohort size × period factor), NON-NORMAL levels u_j and noise (one law per world).
//   noise (M2):    cov(e_it, e_jt) = c_ij / sqrt(w_it w_jt),  c_ij = σ_i σ_j l_i l_j (i ≠ j), c_ii = σ_i²  (thesis; shrinks with volume)
//   noise (shock): e_it = λ_i η_t + ε_it,  var ε_it = s_i²/w_it  (Credibility/Models/Shock.lean; the shock λλᵀ does not shrink)
// Cohort means μ̂_j = Σ_t a_jt X_jt, exposure weights a_jt = w_jt/w_j*; K = cov(μ̂) = Σ + τ² I; target: the level of cohort j.
// The four checks (each printed as numbers this script computes):
//   1  the unbiased estimators of Ĉ (or ĉ_ij), ŝ², τ̂², K̂ are unbiased: mean over draws − truth, in standard errors;
//   2  damping makes K̂ positive definite: share of draws with K̂ PD raw / repaired, and on the draws whose estimated
//      correlation table is PSD (the hypothesis of Handbook res:damped);
//   3  the excess error of the fitted BLUP splits as  E(A+B)² − EA² = EB² + 2E[AB],  A = d*·μ̂ − μ_j (known-parameter error),
//      B = (d̂ − d*)·μ̂ (the effect of estimating): EA² must equal the formula d*ᵀKd* − 2τ²d*_j + τ² (a check of the generator and of K),
//      the split must add up per draw, and the first-order terms g₃ = Σ G_lm E[δ_l δ_m] (Kackar–Harville, G = GᵀKG) and
//      2E[A B_lin], B_lin = Σ δ_l g_l·μ̂, are compared with EB² and 2E[AB] (δ = repaired table − truth, g_l = ∂d*/∂table_l);
//   4  the cross term 2E[AB] under heavy tails: normal, gamma(2), t(5), Lomax(5) noise and levels.
// Run: node studies/runs/article2-numbers.js [draws] > studies/runs/article2-numbers.out.txt   (default 100000; --jobs=k)
//      node studies/runs/article2-numbers.js 100000 --blocks=10 > studies/runs/article2-blocks.out.txt   (about a minute: the two heavy-tailed
//      laws, unequal histories, ten independent blocks; the spread between blocks checks the standard errors of one block)
'use strict';
const L = require('./lib.js');
const { N, jobs } = L.args({ N: 100000 });
const BLOCKS = +((process.argv.find((x) => x.startsWith('--blocks=')) || '').slice(9) || 0);

// ---------- random numbers ----------
function mulberry32(a) { return () => { a |= 0; a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
function makeRng(seed) {
  const u = mulberry32(seed);
  const normal = () => Math.sqrt(-2 * Math.log(1 - u())) * Math.cos(2 * Math.PI * u());
  const gamma = (k) => { // Marsaglia–Tsang, k ≥ 1
    const d = k - 1 / 3, c = 1 / Math.sqrt(9 * d);
    for (;;) { const x = normal(), v = (1 + c * x) ** 3; if (v <= 0) continue; const w = u(); if (Math.log(1 - w) < 0.5 * x * x + d - d * v + d * Math.log(v)) return d * v; }
  };
  return { u, normal, gamma };
}
// standardized laws (mean 0, variance 1) and their excess kurtosis (analytic)
const LAWS = {
  normal: { kurt: 0, make: (r) => () => r.normal() },
  gamma2: { kurt: 3, make: (r) => () => (r.gamma(2) - 2) / Math.SQRT2 },
  t5: { kurt: 6, make: (r) => () => r.normal() / Math.sqrt(2 * r.gamma(2.5) / 5) * Math.sqrt(3 / 5) }, // t_5 has variance 5/3
  lomax5: { kurt: 6 * (125 + 25 - 30 - 2) / (5 * 1 * 2) , make: (r) => { const m = 0.25, sd = Math.sqrt(5 / (16 * 3)); return () => (Math.pow(1 - r.u(), -1 / 5) - 1 - m) / sd; } },
};

// ---------- the design ----------
const J = 6;
const size = [0.4, 0.8, 1.5, 2.5, 4, 6], per = [1, 1.3, 0.7, 1.6, 0.9, 1.2], start = [0, 0, 1, 1, 2, 2];
const sig2 = [1.4, 2, 2.6, 2, 1.6, 2.4];           // M2: σ_j² and shock-world s_j² (noise variance per unit volume)
const lo = [0.5, 0.6, 0.7, 0.8, 0.7, 0.9];          // M2 loadings: ρ_ij = l_i l_j
const lam = [0.35, 0.45, 0.4, 0.5, 0.45, 0.55];     // shock loadings λ_j (C = λλᵀ)
const tau2 = 1;
// histories: 'balanced' (T = 6, all from period 0), 'unequal' (T = 6, cohort j from start_j), 'long' (T = 24, from 3·start_j)
function design(hist) {
  const T = hist === 'long' ? 24 : 6, obs = [], w = [];
  for (let j = 0; j < J; j++) {
    obs.push([]); w.push(Array(T).fill(0));
    for (let t = hist === 'balanced' ? 0 : (hist === 'long' ? 3 : 1) * start[j]; t < T; t++) { obs[j].push(t); w[j][t] = size[j] * per[t % 6]; }
  }
  const ws = w.map(L.sum), a = w.map((r, j) => r.map((v) => v / ws[j]));
  const x = ws.map((v) => v / L.sum(ws));
  return { obs, w, ws, a, x, T };
}

// ---------- linear algebra (small) ----------
const mv = (K, v) => K.map((r) => r.reduce((s, x, j) => s + x * v[j], 0));
const dot = (u, v) => u.reduce((s, x, i) => s + x * v[i], 0);
function chol(A) { // returns lower factor or null if not positive definite
  const n = A.length, Lm = Array.from({ length: n }, () => Array(n).fill(0));
  for (let i = 0; i < n; i++) for (let j = 0; j <= i; j++) {
    let s = A[i][j]; for (let k = 0; k < j; k++) s -= Lm[i][k] * Lm[j][k];
    if (i === j) { if (!(s > 0)) return null; Lm[i][i] = Math.sqrt(s); } else Lm[i][j] = s / Lm[j][j];
  }
  return Lm;
}
function cholSolve(Lm, b) {
  const n = b.length, y = Array(n).fill(0), x = Array(n).fill(0);
  for (let i = 0; i < n; i++) { let s = b[i]; for (let k = 0; k < i; k++) s -= Lm[i][k] * y[k]; y[i] = s / Lm[i][i]; }
  for (let i = n - 1; i >= 0; i--) { let s = y[i]; for (let k = i + 1; k < n; k++) s -= Lm[k][i] * x[k]; x[i] = s / Lm[i][i]; }
  return x;
}
// best linear unbiased weights d (Σ d = 1) for the level of cohort j: K d − ℓ = const, ℓ = τ² e_j.  null if K is not PD.
function blup(K, tauj, j) {
  const Lm = chol(K); if (!Lm) return null;
  const n = K.length, one = Array(n).fill(1), l = Array(n).fill(0); l[j] = tauj;
  const Kl = cholSolve(Lm, l), K1 = cholSolve(Lm, one), s1 = L.sum(K1), b = K1.map((v) => v / s1), c = 1 - L.sum(Kl);
  return Kl.map((v, i) => v + c * b[i]);
}
const mseOf = (K, d, j) => dot(d, mv(K, d)) - 2 * tau2 * d[j] + tau2;

// ---------- the true tables ----------
// noise covariance of the cohort means: Σ_ij = Σ_{t ∈ shared} a_it a_jt · noise_ij,t
function trueNoise(model, D) {
  const S = Array.from({ length: J }, () => Array(J).fill(0));
  for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) for (const t of D.obs[i]) {
    if (!D.obs[j].includes(t)) continue;
    const nv = model === 'M2'
      ? (i === j ? sig2[i] : sig2[i] ** 0.5 * sig2[j] ** 0.5 * lo[i] * lo[j]) / Math.sqrt(D.w[i][t] * D.w[j][t])
      : lam[i] * lam[j] + (i === j ? sig2[i] / D.w[i][t] : 0);
    S[i][j] += D.a[i][t] * D.a[j][t] * nv;
  }
  return S;
}
const trueK = (model, D) => trueNoise(model, D).map((r, i) => r.map((v, j) => v + (i === j ? tau2 : 0)));

// ---------- one data set ----------
function drawData(model, D, law, R) {
  const z = LAWS[law].make(R), X = Array.from({ length: J }, () => Array(D.T).fill(NaN)), u = [], ebar = Array(J).fill(0);
  const eta = Array.from({ length: D.T }, () => z()); // common period factor (M2: the common noise g_t; shock: η_t)
  for (let j = 0; j < J; j++) u.push(Math.sqrt(tau2) * z());
  for (let j = 0; j < J; j++) for (const t of D.obs[j]) {
    const e = model === 'M2'
      ? Math.sqrt(sig2[j] / D.w[j][t]) * (lo[j] * eta[t] + Math.sqrt(1 - lo[j] ** 2) * z())
      : lam[j] * eta[t] + Math.sqrt(sig2[j] / D.w[j][t]) * z();
    X[j][t] = 10 + u[j] + e; ebar[j] += D.a[j][t] * e;
  }
  return { X, u, ebar };
}

// ---------- the estimators (unequal histories) ----------
// residuals r_jt = X_jt − μ̂_j;  returns μ̂ and r
function resid(D, X) {
  const mu = D.a.map((aj, j) => D.obs[j].reduce((s, t) => s + aj[t] * X[j][t], 0));
  const r = X.map((row, j) => row.map((v, t) => (D.obs[j].includes(t) ? v - mu[j] : NaN)));
  return { mu, r };
}
const shared = (D, i, j) => D.obs[i].filter((t) => D.obs[j].includes(t));
// precomputed coefficients, per design and model
function coefs(model, D) {
  const C = { den: [], d: [], h: [], u: [], v: [], Q: [] };
  for (let i = 0; i < J; i++) { C.den.push([]); for (let j = 0; j < J; j++) {
    const S = shared(D, i, j), a = D.a;
    if (model === 'M2') { // Σ_t √(w_it w_jt) r_it r_jt has expectation c_ij · den_ij  (Handbook res:unequal_est, res:pooled)
      const Sij = L.sum(S.map((t) => Math.sqrt(D.w[i][t] * D.w[j][t])));
      const om = (k) => L.sum(S.map((t) => D.w[k][t])) / D.ws[k];
      C.den[i].push(S.length - om(i) - om(j) + Sij * Sij / (D.ws[i] * D.ws[j]));
    } else { // shock, same-period products: E r_it r_jt = d_ijt C_ij (+ δ h_it s_i²)
      C.den[i].push(L.sum(S.map((t) => 1 - a[i][t] - a[j][t] + L.sum(S.map((s) => a[i][s] * a[j][s])))));
    }
  } }
  // shock diagonal: weightings u = 1 and v = w; coefficients dSum, hSum
  const dd = (i, t) => 1 - 2 * D.a[i][t] + L.sum(D.obs[i].map((s) => D.a[i][s] ** 2));
  const hh = (i, t) => (1 - 2 * D.a[i][t]) / D.w[i][t] + L.sum(D.obs[i].map((s) => D.a[i][s] ** 2 / D.w[i][s]));
  C.dd = dd; C.hh = hh;
  C.dS = [[], []]; C.hS = [[], []]; C.det = [];
  for (let i = 0; i < J; i++) {
    for (const [k, f] of [[0, () => 1], [1, (t) => D.w[i][t]]]) {
      C.dS[k].push(L.sum(D.obs[i].map((t) => f(t) * dd(i, t)))); C.hS[k].push(L.sum(D.obs[i].map((t) => f(t) * hh(i, t))));
    }
    C.det.push(C.dS[0][i] * C.hS[1][i] - C.dS[1][i] * C.hS[0][i]);
  }
  // the noise table's coefficient matrices q_ij = Σ_S a_it a_jt (M2: /√(w w)); shock: Σ_S a a for C, Σ a²/w for s²
  C.q = []; for (let i = 0; i < J; i++) { C.q.push([]); for (let j = 0; j < J; j++) {
    const S = shared(D, i, j);
    C.q[i].push(model === 'M2' ? L.sum(S.map((t) => D.a[i][t] * D.a[j][t] / Math.sqrt(D.w[i][t] * D.w[j][t]))) : L.sum(S.map((t) => D.a[i][t] * D.a[j][t])));
  } }
  C.qs = D.obs.map((o, i) => L.sum(o.map((t) => D.a[i][t] ** 2 / D.w[i][t])));
  return C;
}
// estimated shock/covariance table Ĉ (J×J; M2: ĉ_ij; shock: Ĉ_ij), ŝ² (shock only)
function estTable(model, D, C, r) {
  const Ch = Array.from({ length: J }, () => Array(J).fill(0)), s2 = Array(J).fill(0);
  for (let i = 0; i < J; i++) for (let j = i; j < J; j++) {
    if (model === 'M2') {
      const S = shared(D, i, j), v = L.sum(S.map((t) => Math.sqrt(D.w[i][t] * D.w[j][t]) * r[i][t] * r[j][t])) / C.den[i][j];
      Ch[i][j] = Ch[j][i] = v;
    } else if (i !== j) {
      const S = shared(D, i, j), v = L.sum(S.map((t) => r[i][t] * r[j][t])) / C.den[i][j];
      Ch[i][j] = Ch[j][i] = v;
    } else { // two weightings 1 and w, Cramer's rule
      const q0 = L.sum(D.obs[i].map((t) => r[i][t] ** 2)), q1 = L.sum(D.obs[i].map((t) => D.w[i][t] * r[i][t] ** 2));
      Ch[i][i] = (C.hS[1][i] * q0 - C.hS[0][i] * q1) / C.det[i];
      s2[i] = (C.dS[0][i] * q1 - C.dS[1][i] * q0) / C.det[i];
    }
  }
  return { Ch, s2 };
}
// Σ̂_ij from the table (M2: ĉ_ij q_ij; shock: Ĉ_ij q_ij + δ ŝ_i² qs_i)
function noiseHat(model, C, Ch, s2) {
  return Ch.map((row, i) => row.map((v, j) => v * C.q[i][j] + (model === 'shock' && i === j ? s2[i] * C.qs[i] : 0)));
}
// τ̂² = (between − Σ x_j Σ̂_jj + xᵀΣ̂x)/(1 − Σ x²)
function tauHat(D, mu, Sh) {
  const x = D.x, mb = dot(x, mu), btw = L.sum(x.map((xj, j) => xj * (mu[j] - mb) ** 2));
  return (btw - L.sum(x.map((xj, j) => xj * Sh[j][j])) + dot(x, mv(Sh, x))) / (1 - L.sum(x.map((v) => v * v)));
}
// repair: truncate τ̂² (and ŝ², Ĉ_jj) at 0, damp the off-diagonal correlations of the table by θ
function repair(model, C, Ch, s2, th) {
  const Cd = Ch.map((r) => r.slice()), diag = Ch.map((r, i) => Math.max(r[i], 0));
  for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) {
    if (i === j) Cd[i][i] = diag[i]; else Cd[i][j] = diag[i] > 0 && diag[j] > 0 ? th * Ch[i][j] : 0;
  }
  return { Cd, s2d: s2.map((v) => Math.max(v, 0)) };
}
const corrOf = (Ch) => Ch.map((r, i) => r.map((v, j) => (i === j ? 1 : v / Math.sqrt(Ch[i][i] * Ch[j][j]))));
function lmin(R) { // smallest eigenvalue of a small symmetric matrix (Jacobi)
  const n = R.length, A = R.map((r) => r.slice());
  for (let sw = 0; sw < 50; sw++) {
    let off = 0; for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) off += A[p][q] ** 2;
    if (off < 1e-24) break;
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
      if (Math.abs(A[p][q]) < 1e-300) continue;
      const th = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), sn = t * c;
      for (let k = 0; k < n; k++) { const x = A[k][p], y = A[k][q]; A[k][p] = c * x - sn * y; A[k][q] = sn * x + c * y; }
      for (let k = 0; k < n; k++) { const x = A[p][k], y = A[q][k]; A[p][k] = c * x - sn * y; A[q][k] = sn * x + c * y; }
    }
  }
  return Math.min(...A.map((r, i) => r[i]));
}
const isPSD = (R) => { const n = R.length; return !!chol(R.map((r, i) => r.map((v, j) => v + (i === j ? 1e-10 : 0)))) && n > 0; };
const iu = []; for (let i = 0; i < J; i++) for (let j = i; j < J; j++) iu.push([i, j]);

// ---------- one world ----------
const TH = 0.5; // damping
function runWorld(wd, idx) {
  const { model, law, hist } = wd, D = design(hist), C = coefs(model, D), R = makeRng(20261220 + 1000 * idx + (wd.block === undefined ? 0 : 7000003 * (wd.block + 1)));
  const Ktrue = trueK(model, D), Str = trueNoise(model, D), p0 = iu.map(([i, j]) => Ktrue[i][j]).concat([tau2]);
  // truth for the table estimators
  const Ctrue = Array.from({ length: J }, (_, i) => Array.from({ length: J }, (_, j) => (model === 'M2' ? (i === j ? sig2[i] : Math.sqrt(sig2[i] * sig2[j]) * lo[i] * lo[j]) : lam[i] * lam[j])));
  // C3/C4: two targets (smallest, largest cohort), their known-parameter weights and the derivatives g_l = ∂d*/∂table_l
  const targets = [0, J - 1].map((j) => {
    const d = blup(Ktrue, tau2, j), g = [], h = 1e-5;
    for (let l = 0; l < p0.length; l++) {
      const gen = (sgn) => {
        const K = Ktrue.map((r) => r.slice()); let t2 = tau2;
        if (l < iu.length) { const [a, b] = iu[l]; K[a][b] += sgn * h; if (a !== b) K[b][a] += sgn * h; } else t2 += sgn * h; // τ² enters ℓ only (K's diagonal is its own entry)
        return blup(K, t2, j);
      };
      const up = gen(1), dn = gen(-1); g.push(up.map((v, i) => (v - dn[i]) / (2 * h)));
    }
    const G = g.map((gl) => g.map((gm) => dot(gl, mv(Ktrue, gm))));
    return { j, d, g, G, mse: mseOf(Ktrue, d, j), acc: { A2: [], ex: [], B2: [], AB: [], first: [], gap: 0, n: 0, fail: 0, Blin2: [], ABl: [] }, Msum: null };
  });
  // accumulators
  const sumTab = Array(p0.length).fill(0), sum2Tab = Array(p0.length).fill(0); // raw unbiased table (C1)
  const sumPar = { Ch: iu.map(() => 0), Ch2: iu.map(() => 0), s2: Array(J).fill(0), s22: Array(J).fill(0) };
  const THS = [1, 0.8, 0.5, 0], pdTh = THS.map(() => 0);
  let minLm = Infinity, crit = 0, pdCrit = 0, pdRaw = 0, pdRep = 0, tauNeg = 0, psdOK = 0, pdGivenPSD = 0, diagNeg = 0;
  const Mse = p0.map(() => p0.map(() => 0)); // E δ_l δ_m of the repaired table
  for (let n = 0; n < N; n++) {
    const { X, u, ebar } = drawData(model, D, law, R), { mu, r } = resid(D, X);
    const { Ch, s2 } = estTable(model, D, C, r), Sh = noiseHat(model, C, Ch, s2), th = tauHat(D, mu, Sh);
    // C1: raw K̂ = Σ̂ + τ̂² I entries, Ĉ entries, ŝ², τ̂²
    iu.forEach(([i, j], l) => { const v = Sh[i][j] + (i === j ? th : 0); sumTab[l] += v; sum2Tab[l] += v * v; sumPar.Ch[l] += Ch[i][j]; sumPar.Ch2[l] += Ch[i][j] ** 2; });
    sumTab[iu.length] += th; sum2Tab[iu.length] += th * th;
    for (let j = 0; j < J; j++) { sumPar.s2[j] += s2[j]; sumPar.s22[j] += s2[j] ** 2; }
    // C2: positive definiteness
    const Kraw = Sh.map((row, i) => row.map((v, j) => v + (i === j ? th : 0)));
    if (chol(Kraw)) pdRaw++;
    if (th < 0) tauNeg++;
    if (Ch.some((row, i) => row[i] <= 0)) diagNeg++;
    const thd = Math.max(th, 0), Kof = (t) => { const rp = repair(model, C, Ch, s2, t), Sd = noiseHat(model, C, rp.Cd, rp.s2d); return Sd.map((row, i) => row.map((v, j) => v + (i === j ? thd : 0))); };
    THS.forEach((t, k) => { if (chol(Kof(t))) pdTh[k]++; });
    const Krep = Kof(TH), okRep = !!chol(Krep); if (okRep) pdRep++;
    // hypothesis of res:damped on the table the repair damps: truncated diagonal (a zero row has correlation 0), all noise variances > 0, table PSD
    const dg = Ch.map((row, i) => Math.max(row[i], 0)), Rtr = Ch.map((row, i) => row.map((v, j) => (i === j ? 1 : dg[i] > 0 && dg[j] > 0 ? v / Math.sqrt(dg[i] * dg[j]) : 0)));
    const rp5 = repair(model, C, Ch, s2, TH), Sd5 = noiseHat(model, C, rp5.Cd, rp5.s2d);
    const lm = lmin(Rtr), posNoise = Sd5.every((row, i) => row[i] > 0), hyp = lm >= -1e-9 && posNoise;
    if (hyp) { psdOK++; if (okRep) pdGivenPSD++; }
    minLm = Math.min(minLm, lm);
    // sharper sufficient condition: θR̂ + (1−θ)I is PD iff λ_min(R̂) > −(1−θ)/θ; then the repaired K̂ is PD
    if (lm > -(1 - TH) / TH + 1e-9 && posNoise) { crit++; if (okRep) pdCrit++; }
    // C3/C4: the fitted rule against the known-parameter rule, per target
    const delta = iu.map(([i, j]) => Krep[i][j] - Ktrue[i][j]).concat([thd - tau2]);
    for (let l = 0; l < delta.length; l++) for (let m = 0; m < delta.length; m++) Mse[l][m] += delta[l] * delta[m];
    const muc = u.map((v, j) => v + ebar[j]); // centred cohort means (the common level m cancels: weights sum to 1)
    for (const tg of targets) {
      const dh = okRep ? blup(Krep, thd, tg.j) : null;
      if (!dh) { tg.acc.fail++; continue; }
      const A = dot(tg.d, muc) - u[tg.j], B = dot(dh.map((v, i) => v - tg.d[i]), muc);
      const gm = tg.g.map((gl) => dot(gl, muc)), Bl = L.sum(delta.map((dl, l) => dl * gm[l]));
      tg.acc.A2.push(A * A); tg.acc.B2.push(B * B); tg.acc.AB.push(2 * A * B); tg.acc.ex.push((A + B) ** 2 - A * A);
      tg.acc.Blin2.push(Bl * Bl); tg.acc.ABl.push(2 * A * Bl);
      tg.acc.gap = Math.max(tg.acc.gap, Math.abs((A + B) ** 2 - A * A - (B * B + 2 * A * B)));
    }
  }
  // summaries
  const z1 = []; // C1: bias in standard errors, per table entry
  const tabNames = iu.map(([i, j]) => `K${i}${j}`).concat(['tau2']);
  for (let l = 0; l < p0.length; l++) { const m = sumTab[l] / N, se = Math.sqrt((sum2Tab[l] / N - m * m) / N); z1.push({ name: tabNames[l], bias: m - p0[l], z: (m - p0[l]) / se, rel: (m - p0[l]) / Math.abs(p0[l]) }); }
  const zC = iu.map(([i, j], l) => { const m = sumPar.Ch[l] / N, se = Math.sqrt((sumPar.Ch2[l] / N - m * m) / N); return (m - Ctrue[i][j]) / se; });
  const zS = model === 'shock' ? [...Array(J).keys()].map((j) => { const m = sumPar.s2[j] / N, se = Math.sqrt((sumPar.s22[j] / N - m * m) / N); return (m - sig2[j]) / se; }) : [];
  for (const row of Mse) for (let m = 0; m < row.length; m++) row[m] /= N;
  const tg = targets.map((t) => {
    const a = t.acc, n = a.A2.length, ms = (x) => L.meanSE(x), pc = (x) => ({ m: 100 * x.m / t.mse, se2: 200 * x.se / t.mse });
    let g3 = 0; for (let l = 0; l < p0.length; l++) for (let m = 0; m < p0.length; m++) g3 += t.G[l][m] * Mse[l][m];
    return { j: t.j, mse: t.mse, fail: a.fail, n, A2: pc(ms(a.A2)), A2z: (ms(a.A2).m - t.mse) / ms(a.A2).se, ex: pc(ms(a.ex)), B2: pc(ms(a.B2)), AB: pc(ms(a.AB)), ABz: ms(a.AB).m / ms(a.AB).se,
      g3: 100 * g3 / t.mse, Blin2: pc(ms(a.Blin2)), ABl: pc(ms(a.ABl)), gap: a.gap };
  });
  return { wd, z1, zC, zS, pdRaw: pdRaw / N, pdRep: pdRep / N, pdTh: pdTh.map((v) => v / N), THS, tauNeg: tauNeg / N, hyp: psdOK / N, pdHyp: psdOK ? pdGivenPSD / psdOK : NaN, crit: crit / N, pdCrit: crit ? pdCrit / crit : NaN, minLm, diagNeg: diagNeg / N, tg,
    minDen: Math.min(...iu.map(([i, j]) => C.den[i][j])), minDet: Math.min(...C.det.map(Math.abs)) };
}

// ---------- worlds and report ----------
const worlds = []; for (const hist of ['balanced', 'unequal', 'long']) for (const model of ['M2', 'shock']) for (const law of Object.keys(LAWS)) worlds.push({ model, law, hist });
if (BLOCKS) {
  worlds.length = 0;
  for (const model of ['M2', 'shock']) for (const law of ['t5', 'lomax5']) for (let block = 0; block < BLOCKS; block++) worlds.push({ model, law, hist: 'unequal', block });
}
const f = (x, d = 1) => (Number.isFinite(x) ? x.toFixed(d) : 'NaN');
const label = (w) => `${w.model.padEnd(5)} ${w.law.padEnd(6)} ${w.hist.padEnd(8)}`;

L.mapWorlds(__filename, worlds, runWorld, jobs, () => 1).then((rows) => {
  const P = console.log;
  if (BLOCKS) {
    P(`Heavy tails, unequal histories: ${BLOCKS} independent blocks of ${N} data sets, seeds separate from the main run. In % of the known-parameter MSE.`);
    P('world          target   | term  | mean of blocks | smallest, largest block | 2 SE of one block: from the spread between blocks | as estimated inside a block (median, smallest, largest)');
    for (const model of ['M2', 'shock']) for (const law of ['t5', 'lomax5']) for (const k of [0, 1]) for (const [nm, key] of [['EB2', 'B2'], ['2EAB', 'AB'], ['price', 'ex']]) {
      const v = rows.filter((r) => r.wd.model === model && r.wd.law === law).map((r) => r.tg[k][key]), m = v.map((x) => x.m), s = v.map((x) => x.se2).sort((a, b) => a - b), q = L.meanSE(m);
      P(`${model.padEnd(5)} ${law.padEnd(6)} ${k ? 'largest ' : 'smallest'} | ${nm.padEnd(5)} | ${f(q.m).padStart(6)} | ${f(Math.min(...m))}, ${f(Math.max(...m))} | ${f(2 * q.se * Math.sqrt(BLOCKS), 2)} | ${f(s[BLOCKS >> 1], 2)}, ${f(s[0], 2)}, ${f(s[BLOCKS - 1], 2)}`);
    }
    return;
  }
  P(`Article 2 evidence (S180): J = ${J} cohorts, T = 6 periods (24 in 'long'), ${N} draws per world, damping θ = ${TH}, τ² = ${tau2}.`);
  P(`Cohort sizes ${size.join(', ')}; period factors ${per.join(', ')}; unequal histories start at periods ${start.join(', ')} ('long': ×3; balanced: all start at 0).`);
  P(`Laws (levels, common factor and cell noise all from one law); excess kurtosis: ${Object.entries(LAWS).map(([k, v]) => `${k} ${f(v.kurt, 1)}`).join(', ')}.`);
  P(`Smallest estimator denominators over all designs and pairs (must be > 0): pair denominator ${f(Math.min(...rows.map((r) => r.minDen)), 3)}, |2x2 determinant| ${f(Math.min(...rows.map((r) => r.minDet)), 4)}.`);
  P();
  P('CHECK 1. Unbiasedness of the raw (untruncated, undamped) estimators: bias in standard errors of the mean over the draws.');
  P('  K̂ = Σ̂ + τ̂²I has 21 distinct entries and τ̂² one more; Ĉ (M2: ĉ_ij, shock: Ĉ_ij) 21 entries; ŝ² (shock) 6.');
  P('world                    | max|z| K̂,τ̂² (22) | max|z| Ĉ (21) | max|z| ŝ² | #|z|>3 of 49 | max |bias|/truth, K̂');
  for (const r of rows) {
    const zk = r.z1.map((x) => Math.abs(x.z)), zc = r.zC.map(Math.abs), zs = r.zS.map(Math.abs);
    const n3 = [...zk, ...zc, ...zs].filter((v) => v > 3).length;
    P(`${label(r.wd)} | ${f(Math.max(...zk), 2).padStart(10)}        | ${f(Math.max(...zc), 2).padStart(8)}      | ${(zs.length ? f(Math.max(...zs), 2) : '-').padStart(6)}    | ${String(n3).padStart(4)}         | ${f(100 * Math.max(...r.z1.map((x) => Math.abs(x.rel))), 2)}%`);
  }
  P();
  P('CHECK 2. Damping and positive definiteness (Handbook res:damped): shares of draws.');
  P('  "raw": K̂ = Σ̂ + τ̂²I as it comes; "repaired": τ̂², ŝ², Ĉ_jj truncated at 0 and off-diagonal correlations of Ĉ times θ.');
  P('  repaired K̂ PD by damping factor θ (θ = 1: truncation only; θ = 0: correlation ignored).');
  P('  "R̂ PSD": the hypothesis of res:damped (table of truncated Ĉ, all noise variances > 0); "λ>−1": the sharper condition λ_min(R̂) > −(1−θ)/θ at θ = 0.5.');
  P('world                    | τ̂²<0  | some Ĉ_jj ≤ 0 | raw K̂ PD | PD θ=1 | θ=0.8 | θ=0.5 | θ=0 | R̂ PSD | PD given PSD | λ>−1  | PD given λ>−1 | min λ(R̂)');
  for (const r of rows) P(`${label(r.wd)} | ${f(100 * r.tauNeg, 1).padStart(5)}% | ${f(100 * r.diagNeg, 1).padStart(10)}%   | ${f(100 * r.pdRaw, 1).padStart(7)}% | ${r.pdTh.map((v) => `${f(100 * v, 1).padStart(5)}%`).join(' | ')} | ${f(100 * r.hyp, 1).padStart(5)}% | ${(Number.isNaN(r.pdHyp) ? 'n/a' : f(100 * r.pdHyp, 2) + '%').padStart(9)}    | ${f(100 * r.crit, 1).padStart(5)}% | ${(Number.isNaN(r.pdCrit) ? 'n/a' : f(100 * r.pdCrit, 2) + '%').padStart(9)}     | ${f(r.minLm, 2).padStart(6)}`);
  P();
  P('CHECKS 3 and 4. Error split of the fitted BLUP on the cohort means (repaired K̂, θ = 0.5), target = level of cohort j.');
  P('  Everything in % of the known-parameter MSE (d*ᵀKd* − 2τ²d*_j + τ²), ± 2 SE.  EA²: should be 100;  excess = E(A+B)² − EA²;');
  P('  split = EB² + 2E[AB]  (price of estimating + cross term; |excess − split| is the largest per-draw gap, in units of the MSE);');
  P('  g₃ = ΣG_lm E[δ_lδ_m] (first-order price), EB_lin² and 2E[A B_lin] (first-order forms of the same two terms).');
  for (const jt of [0, J - 1]) {
    P(`target cohort ${jt} (${jt === 0 ? 'smallest' : 'largest'}):`);
    P('world                    | known MSE | EA² (z)       | excess         | EB²           | 2E[AB]         (z)   | g₃    | EB_lin²       | 2E[A B_lin]    | fail');
    for (const r of rows) {
      const t = r.tg.find((x) => x.j === jt), pm = (x) => `${f(x.m, 1)}±${f(x.se2, 1)}`;
      P(`${label(r.wd)} | ${f(t.mse, 4).padStart(9)} | ${f(t.A2.m, 1).padStart(6)} (${f(t.A2z, 1).padStart(4)}) | ${pm(t.ex).padStart(14)} | ${pm(t.B2).padStart(13)} | ${pm(t.AB).padStart(14)} (${f(t.ABz, 1).padStart(5)}) | ${f(t.g3, 1).padStart(5)} | ${pm(t.Blin2).padStart(13)} | ${pm(t.ABl).padStart(14)} | ${t.fail}`);
    }
  }
  P();
  P(`Largest per-draw gap |(A+B)² − A² − (B² + 2AB)| over all worlds and draws: ${Math.max(...rows.flatMap((r) => r.tg.map((t) => t.gap))).toExponential(1)} (rounding).`);
  P();
  P('SUMMARY (every figure below is computed from the rows above).');
  const all1 = rows.flatMap((r) => [...r.z1.map((x) => x.z), ...r.zC, ...r.zS]).map(Math.abs);
  P(`1. Unbiasedness: ${all1.length} estimator entries over ${rows.length} worlds; max |z| ${f(Math.max(...all1), 2)}; entries with |z| > 3: ${all1.filter((v) => v > 3).length}; with |z| > 2: ${all1.filter((v) => v > 2).length} (expected about ${f(0.0455 * all1.length, 0)} if exactly unbiased).`);
  const rawBad = rows.map((r) => 1 - r.pdRaw), hasNeg = rows.map((r) => r.wd.model);
  P(`2. Positive definiteness: raw K̂ is not PD in ${f(100 * Math.min(...rawBad), 1)}–${f(100 * Math.max(...rawBad), 1)}% of draws (worst world: ${label(rows[rawBad.indexOf(Math.max(...rawBad))].wd).trim()}); repaired with θ = 1 in ${f(100 * Math.min(...rows.map((r) => 1 - r.pdTh[0])), 2)}–${f(100 * Math.max(...rows.map((r) => 1 - r.pdTh[0])), 1)}%; with θ = 0.8, 0.5, 0 in ${f(100 * Math.max(...rows.flatMap((r) => [1, 2, 3].map((k) => 1 - r.pdTh[k]))), 2)}% at most.`);
  const unM2 = rows.filter((r) => r.wd.model === 'M2' && r.wd.hist === 'unequal');
  P(`   With unequal histories under (M2) the estimated correlation table is PSD in ${f(100 * Math.max(...unM2.map((r) => r.hyp)), 1)}% of draws (min λ ${f(Math.min(...unM2.map((r) => r.minLm)), 2)}), so res:damped's hypothesis is never met there, but λ_min > −(1−θ)/θ is: PD given that condition in ${f(100 * Math.min(...rows.filter((r) => !Number.isNaN(r.pdCrit)).map((r) => r.pdCrit)), 2)}% of draws in every world.`);
  const shk = rows.filter((r) => r.wd.model === 'shock');
  P(`   Under the shock model Ĉ_jj ≤ 0 for some cohort in ${f(100 * Math.min(...shk.map((r) => r.diagNeg)), 1)}–${f(100 * Math.max(...shk.map((r) => r.diagNeg)), 1)}% of draws (the shock variance is weakly identified next to s²/w); the truncation is what makes the repair work.`);
  const tgs = rows.flatMap((r) => r.tg), zA = tgs.map((t) => Math.abs(t.A2z));
  P(`3. Error split: EA² against the formula: ${tgs.length} comparisons, max |z| ${f(Math.max(...zA), 2)}, |z| > 2 in ${zA.filter((v) => v > 2).length}, mean z ${f(tgs.reduce((s2, t) => s2 + t.A2z, 0) / tgs.length, 2)}; split adds up per draw to ${Math.max(...tgs.map((t) => t.gap)).toExponential(1)}.`);
  const ratio = (sel) => { const v = rows.filter(sel).flatMap((r) => r.tg.map((t) => t.g3 / t.B2.m)); return `${f(Math.min(...v), 2)}–${f(Math.max(...v), 2)}`; };
  P(`   First-order price g₃ / simulated EB²: (M2), normal law: ${ratio((r) => r.wd.model === 'M2' && r.wd.law === 'normal')}; (M2), all laws: ${ratio((r) => r.wd.model === 'M2')}; shock, normal law: ${ratio((r) => r.wd.model === 'shock' && r.wd.law === 'normal')}; shock, all laws: ${ratio((r) => r.wd.model === 'shock')}.`);
  P('4. Cross term 2E[AB] (% of known MSE) by law, unequal histories; excess kurtosis 0 / 3 / 6 / 70.8:');
  for (const model of ['M2', 'shock']) for (const jt of [0, J - 1]) {
    const v = Object.keys(LAWS).map((law) => rows.find((r) => r.wd.model === model && r.wd.hist === 'unequal' && r.wd.law === law).tg.find((t) => t.j === jt));
    P(`   ${model.padEnd(5)} cohort ${jt}: cross ${v.map((t) => f(t.AB.m, 1).padStart(6)).join(' / ')};  EB² ${v.map((t) => f(t.B2.m, 1).padStart(5)).join(' / ')};  excess ${v.map((t) => f(t.ex.m, 1).padStart(6)).join(' / ')};  cross/EB² ${v.map((t) => f(t.AB.m / t.B2.m, 2).padStart(5)).join(' / ')}`);
  }
  const neg = rows.filter((r) => r.wd.law === 'lomax5').flatMap((r) => r.tg.map((t) => t.ex.m + t.ex.se2 < 0));
  P(`   Excess below zero (fitted rule beats the known-parameter linear BLUP, beyond 2 SE) in ${neg.filter(Boolean).length} of ${neg.length} Lomax(5) rows.`);
  const sk = [0, J - 1].flatMap((jt) => ['M2', 'shock'].map((model) => { const g = (law) => rows.find((r) => r.wd.model === model && r.wd.hist === 'unequal' && r.wd.law === law).tg.find((t) => t.j === jt).AB.m; return `${model} c${jt}: gamma(2) ${f(g('gamma2'), 1)} (skew 1.4, kurt 3) vs t5 ${f(g('t5'), 1)} (skew 0, kurt 6)`; }));
  P(`   Skewness against kurtosis: ${sk.join('; ')}.`);
});
