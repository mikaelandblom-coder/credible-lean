// S158: structured noise covariance K = L + C + S judged by premium error, per cohort and for the TOTAL
// (review lead L2, first step; after S107/S113 on the crop data, S33–S35 on tapers, S144/S146 on the shock).
// Exploration. World (all second moments, normal draws only for convenience):
//   J cohorts at random points of the unit square; levels μ_j = θ_j ~ N(0, τ²), τ² = 1 (m = 0 w.l.o.g.);
//   volumes w_jt = V_j·exp(0.2 n_jt), V_j = exp(z_j) (lognormal, sd 1: very unequal); T = 3, 5, 10 years;
//   noise of cohort-year mean X_jt − μ_j has Cov = K_jk / √(w_jt w_kt) (thesis form), independent over years;
//   K = D^½ ρ D^½, D_j = σ0² s_j², σ0² = 3τ², s_j = exp(0.3 z), and the correlation
//     ρ = (1 − c_L − h_j) I + c_L·exp(−d/R) + Λ Λᵀ     (h_j = Σ_k λ_jk²)
//   i.e. a distance-decay shock (L, range R = 0.3), common factors (C, loadings Λ), a diagonal remainder (S).
//   Worlds: W0 none; W1 L only (c_L = .4); W2 one factor (h = .3, same sign); W3 two factors (h = .3, random signs);
//   W4 L + one factor (.25, .2); W5 L + two factors (.25, .2, random signs).
// Fits: every rule shares the per-cohort σ̂_j² = Σ w r²/(T−1) and the pair estimates ρ̂_jk (unbiased for ρσσ, thesis
// §2.8: Q_jk / ((T−2) + S_jk²/(W_j W_k))), and differs in the correlation matrix R̂ put into K̂ = σ̂ R̂ σ̂:
//   diag    R̂ = I (BS with per-cohort variances; ignores correlation)
//   unstr   the clipped pair matrix, projected to PSD (eigenvalues ≥ .02, unit diagonal)
//   taper   unstr ∘ Wendland(d/θ), θ from {.1,.2,.35,.6,1,∞} by leave-one-year-out loss on the held-out year's
//           cross products (the only tuning, data-driven; no hand-set θ)
//   dist    S107's fit: (1 − r∞ − r₀)I + r∞11ᵀ + r₀ exp(−d/R), R on a log grid, constrained least squares on pairs
//   rank    principal-axis factor model, rank k ∈ {0,1,2,3} by the same leave-one-year-out loss
//   rank1, rank2  the same with k fixed at 1 or 2 (a known rank: not available in practice, it separates the value of the
//           structure from the cost of choosing it)
//   dist+rank  dist, then a rank-k factor (k ∈ {0,1,2}, same loss) on the residual pair matrix
//   diagT   R̂ = I with the true σ_j (independence, variances known), oracle  the true ρ and σ: the floor of the plug-in
//           premium; oracle against diagT is the value of the correlation structure alone, diag against diagT the cost of σ̂
// Premium given K̂: M̂_jk = K̂_jk S_jk/(W_j W_k) is the covariance of the cohort means' noise; τ̂² = moment estimate
// [Σ(m_j − m̄)² − (tr M̂ − 1ᵀM̂1/J)]/(J − 1) (floored at 0.01 τ²); Ω̂ = τ̂² I + M̂; GLS mean b; BLUP μ̂ = b + τ̂² Ω̂⁻¹(m − b1).
// levK, totK: the same two scores with τ² given (isolates K̂'s effect from the noisy moment estimate τ̂²).
// Scores, next year with volumes V_j (shares v_j = V_j/ΣV), τ² units:
//   lev   Σ v_j (μ̂_j − θ_j)²           per-cohort premium error (volume weighted), against the true level
//   tot   (Σ v_j (μ̂_j − θ_j))²          error of the total premium, against the true level
//   rlz   (Σ v_j (μ̂_j − X_j,T+1))²      the same against the realized next year (adds the total's noise: rule-free)
//   risk  log( v'K̂ₙv / v'Kₙv )           K̂'s statement of the noise variance of the TOTAL against the truth
// Paired differences against `diag` over replicates give the SEs. Run: node studies/runs/struct-k-totals.js [J=30] [R=300] [T list=3,5,10] [worlds=0..5]
'use strict';
const E = require('../../app/engine.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const J = +(process.argv[2] || 30), REPS = +(process.argv[3] || 300);
const TS = (process.argv[4] || '3,5,10').split(',').map(Number);
const WS = (process.argv[5] || '0,1,2,3,4,5').split(',').map(Number);
const WORLDS = [
  { name: 'W0 none', cL: 0, hF: 0, k: 0 }, { name: 'W1 L', cL: 0.4, hF: 0, k: 0 },
  { name: 'W2 C1', cL: 0, hF: 0.3, k: 1 }, { name: 'W3 C2', cL: 0, hF: 0.3, k: 2 },
  { name: 'W4 L+C1', cL: 0.25, hF: 0.2, k: 1 }, { name: 'W5 L+C2', cL: 0.25, hF: 0.2, k: 2 },
];
const RANGE = 0.3, SIG0 = 3, TAU2 = 1;
const RULES = ['diag', 'unstr', 'taper', 'dist', 'rank', 'rank1', 'rank2', 'dist+rank', 'diagT', 'oracle'];
const THETAS = [0.1, 0.2, 0.35, 0.6, 1, Infinity];
const RGRID = Array.from({ length: 31 }, (_, i) => 0.02 * Math.pow(100, i / 30));   // 0.02 … 2 (unit square)

// ---------------------------------------------------------------- linear algebra helpers
const mat = (n, f) => Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => f(i, j)));
function projectCorr(A, floor) {   // eigenvalue floor, then unit diagonal
  const { values, vectors } = E.eigenSym(A), n = A.length;
  const B = mat(n, () => 0);
  values.forEach((l, k) => { const lk = Math.max(l, floor), v = vectors[k]; for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) B[i][j] += lk * v[i] * v[j]; });
  return mat(n, (i, j) => B[i][j] / Math.sqrt(B[i][i] * B[j][j]));
}
const wendland = (d, th) => (d >= th ? 0 : Math.pow(1 - d / th, 4) * (1 + 4 * d / th));
// principal-axis factor model from the correlation-scale matrix Rs (off-diagonal used): returns loadings (J × k)
function factorFrom(eig, n, k, h0) {   // one-step: top-k eigenpairs of the matrix whose diagonal is h0
  const L = [];
  for (let q = 0; q < k; q++) {
    const idx = eig.values.length - 1 - q, l = eig.values[idx];
    if (!(l > 0)) break;
    L.push(eig.vectors[idx].map((x) => x * Math.sqrt(l)));
  }
  return L;   // k vectors of length n
}
function rankFit(Rs, k, iters) {   // R̂ = ΛΛ' + diag(1 − h), h ≤ .95
  const n = Rs.length;
  if (k === 0) return { R: mat(n, (i, j) => (i === j ? 1 : 0)), L: [] };
  let h = new Array(n).fill(0.3), L = [];
  for (let it = 0; it < iters; it++) {
    const A = mat(n, (i, j) => (i === j ? h[i] : Rs[i][j]));
    L = factorFrom(E.eigenSym(A), n, k);
    h = h.map((_, i) => Math.min(0.95, sum(L.map((v) => v[i] * v[i]))));
  }
  const s = L.map((v) => v.map((x, i) => (h[i] === sum(L.map((u) => u[i] * u[i])) ? x : x * Math.sqrt(h[i] / sum(L.map((u) => u[i] * u[i]))))));
  return { R: mat(n, (i, j) => (i === j ? 1 : sum(s.map((v) => v[i] * v[j])))), L: s, h };
}

// ---------------------------------------------------------------- data statistics from a set of years
function stats(X, W, yrs) {
  const n = X.length, T = yrs.length;
  const Wj = X.map((_, j) => sum(yrs.map((t) => W[j][t])));
  const m = X.map((x, j) => sum(yrs.map((t) => W[j][t] * x[t])) / Wj[j]);
  const sig2 = X.map((x, j) => Math.max(sum(yrs.map((t) => W[j][t] * (x[t] - m[j]) ** 2)) / Math.max(T - 1, 1), 1e-6));
  const S = mat(n, () => 0), Rs = mat(n, () => 0);
  for (let j = 0; j < n; j++) for (let k = j; k < n; k++) {
    let s = 0, q = 0;
    for (const t of yrs) { const c = Math.sqrt(W[j][t] * W[k][t]); s += c; q += c * (X[j][t] - m[j]) * (X[k][t] - m[k]); }
    S[j][k] = S[k][j] = s;
    if (j === k) { Rs[j][j] = 1; continue; }
    const r = q / (Math.sqrt(sig2[j] * sig2[k]) * ((T - 2) + s * s / (Wj[j] * Wj[k])));
    Rs[j][k] = Rs[k][j] = Math.max(-0.99, Math.min(0.99, r));
  }
  return { n, m, Wj, sig2, S, Rs, T };
}

// ---------------------------------------------------------------- correlation fits from stats
function distFit(st, dist) {   // S107: r∞, r₀ ≥ 0, r∞ + r₀ ≤ 1 by least squares on the pairs, R on the grid
  const n = st.n, d = [], y = [];
  for (let j = 0; j < n; j++) for (let k = j + 1; k < n; k++) { d.push(dist[j][k]); y.push(st.Rs[j][k]); }
  const N = y.length, sy = sum(y), syy = sum(y.map((v) => v * v));
  let best = null;
  const cl = (x) => Math.min(1, Math.max(0, x));
  for (const R of RGRID) {
    const e = d.map((v) => Math.exp(-v / R)), se = sum(e), see = sum(e.map((v) => v * v)), sey = sum(e.map((v, i) => v * y[i]));
    const loss = (a, b) => syy - 2 * a * sy - 2 * b * sey + a * a * N + 2 * a * b * se + b * b * see;
    const det = N * see - se * se;
    const cands = [[0, 0], [cl(sy / N), 0], [0, cl(sey / see)]];
    if (det > 1e-12) cands.push([(see * sy - se * sey) / det, (N * sey - se * sy) / det]);
    const f0 = loss(1, 0), f5 = loss(0.5, 0.5), f1 = loss(0, 1), A2 = 2 * (f0 - 2 * f5 + f1), B1 = -3 * f0 + 4 * f5 - f1;
    const bb = A2 > 0 ? cl(-B1 / (2 * A2)) : 0; cands.push([1 - bb, bb]);
    for (const [a, b] of cands) {
      if (a < 0 || b < 0 || a + b > 1 + 1e-12) continue;
      const l = loss(a, b); if (!best || l < best.l) best = { l, rinf: a, r0: b, R };
    }
  }
  const R = mat(n, (i, j) => (i === j ? 1 : best.rinf + best.r0 * Math.exp(-dist[i][j] / best.R)));
  return { R, fit: best };
}
function fitRule(rule, st, dist, hyp) {   // hyp: chosen hyper-parameter (θ index, k)
  const n = st.n;
  if (rule === 'diag') return mat(n, (i, j) => (i === j ? 1 : 0));
  if (rule === 'unstr') return projectCorr(st.Rs, 0.02);
  if (rule === 'taper') return projectCorr(mat(n, (i, j) => (i === j ? 1 : st.Rs[i][j] * (THETAS[hyp] === Infinity ? 1 : wendland(dist[i][j], THETAS[hyp])))), 0.02);
  if (rule === 'dist') return distFit(st, dist).R;
  if (rule === 'rank') return rankFit(st.Rs, hyp, 4).R;
  if (rule === 'rank1') return rankFit(st.Rs, 1, 4).R;
  if (rule === 'rank2') return rankFit(st.Rs, 2, 4).R;
  if (rule === 'dist+rank') {
    const B = distFit(st, dist).R;
    if (hyp === 0) return B;
    const res = mat(n, (i, j) => (i === j ? 0 : st.Rs[i][j] - B[i][j]));
    const f = rankFit(res, hyp, 4);   // diag(res) = 0 start; factor part of the residual
    const sub = f.L, h = (f.h || []);
    return projectCorr(mat(n, (i, j) => (i === j ? 1 : B[i][j] + sum(sub.map((v) => v[i] * v[j])))), 0.02);
  }
}

// ---------------------------------------------------------------- premium from K̂
function premium(st, Rh, sgv, tauFix) {   // sgv: the σ's in K̂ (estimated, or true for the oracle); tauFix: τ² given
  const n = st.n, sg = sgv;
  const M = mat(n, (j, k) => Rh[j][k] * sg[j] * sg[k] * st.S[j][k] / (st.Wj[j] * st.Wj[k]));
  const mb = sum(st.m) / n, ss = sum(st.m.map((x) => (x - mb) ** 2));
  const trM = sum(M.map((r, i) => r[i])), tot = sum(M.map((r) => sum(r)));
  const tau2 = tauFix || Math.max((ss - (trM - tot / n)) / (n - 1), 0.01);
  const Om = mat(n, (i, j) => M[i][j] + (i === j ? tau2 : 0));
  const one = E.solve(Om, new Array(n).fill(1)), b = sum(E.solve(Om, st.m)) / sum(one);
  const z = E.solve(Om, st.m.map((x) => x - b));
  return { mu: z.map((x) => b + tau2 * x), tau2 };
}

// ---------------------------------------------------------------- cross-validated choice of the hyper-parameter
function cvChoose(rule, X, W, dist, cands) {
  const T = X[0].length, n = X.length;
  const loss = cands.map(() => 0);
  for (let t = 0; t < T; t++) {
    const yrs = [...Array(T).keys()].filter((s) => s !== t), st = stats(X, W, yrs);
    const u = X.map((x, j) => Math.sqrt(W[j][t]) * (x[t] - st.m[j]));
    const sg = st.sig2.map(Math.sqrt);
    let eig = null, B = null;
    if (rule === 'rank') eig = E.eigenSym(mat(n, (i, j) => (i === j ? 0.3 : st.Rs[i][j])));
    if (rule === 'dist+rank') { B = distFit(st, dist).R; eig = E.eigenSym(mat(n, (i, j) => (i === j ? 0.1 : st.Rs[i][j] - B[i][j]))); }
    cands.forEach((c, ci) => {
      let Rh;
      if (rule === 'taper') Rh = mat(n, (i, j) => (i === j ? 1 : st.Rs[i][j] * (THETAS[c] === Infinity ? 1 : wendland(dist[i][j], THETAS[c]))));
      else {
        const L = c === 0 ? [] : factorFrom(eig, n, c), base = rule === 'rank' ? null : B;
        Rh = mat(n, (i, j) => (i === j ? 1 : (base ? base[i][j] : 0) + sum(L.map((v) => v[i] * v[j]))));
      }
      let l = 0;
      for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) l += (u[i] * u[j] - sg[i] * sg[j] * Rh[i][j]) ** 2;
      loss[ci] += l;
    });
  }
  return cands[loss.indexOf(Math.min(...loss))];
}

// ---------------------------------------------------------------- one replicate
function replicate(world, T, rng, geomCache) {
  const n = J, { dist } = geomCache;
  const z = (f) => Array.from({ length: n }, f);
  const s = z(() => Math.exp(0.3 * rng.normal())), V = z(() => Math.exp(rng.normal()));
  const nf = world.k, Lam = Array.from({ length: nf }, () => z(() => 0));
  for (let q = 0; q < nf; q++) for (let j = 0; j < n; j++) Lam[q][j] = Math.sqrt(world.hF / nf) * (nf === 1 ? 1 + 0.3 * rng.normal() : rng.normal());
  for (let j = 0; j < n; j++) {   // keep c_L + h_j ≤ .95 so that ρ = (1 − c_L − h)I + c_L E + ΛΛᵀ is PSD with unit diagonal
    const hj = sum(Lam.map((v) => v[j] * v[j]));
    if (hj > 0 && world.cL + hj > 0.95) for (const v of Lam) v[j] *= Math.sqrt((0.95 - world.cL) / hj);
  }
  const rho = mat(n, (i, j) => (i === j ? 1 : world.cL * Math.exp(-dist[i][j] / RANGE) + sum(Lam.map((v) => v[i] * v[j]))));
  const sg = s.map((x) => Math.sqrt(SIG0 * TAU2) * x);
  const K = mat(n, (i, j) => rho[i][j] * sg[i] * sg[j]);
  const Lc = E.cholesky(K);
  const theta = z(() => Math.sqrt(TAU2) * rng.normal());
  const W = V.map((v) => Array.from({ length: T }, () => v * Math.exp(0.2 * rng.normal())));
  const X = theta.map((th) => new Array(T).fill(th));
  for (let t = 0; t <= T; t++) {
    const g = z(() => rng.normal()), u = Lc.map((row) => sum(row.map((a, k) => a * g[k])));
    for (let j = 0; j < n; j++) {
      if (t < T) X[j][t] += u[j] / Math.sqrt(W[j][t]);
      else X.next = (X.next || z(() => 0)), X.next[j] = theta[j] + u[j] / Math.sqrt(V[j]);
    }
  }
  const nxt = X.next, sV = sum(V), v = V.map((x) => x / sV);
  const Kn = (Kmat) => sum(v.map((vi, i) => sum(v.map((vj, j) => vi * vj * Kmat[i][j] / Math.sqrt(V[i] * V[j])))));
  const trueRisk = Kn(K);
  // fit
  const all = [...Array(T).keys()], st = stats(X, W, all);
  const sgh = st.sig2.map(Math.sqrt);
  const out = {};
  const hyps = {
    taper: cvChoose('taper', X, W, dist, THETAS.map((_, i) => i)),
    rank: cvChoose('rank', X, W, dist, [0, 1, 2, 3]),
    'dist+rank': cvChoose('dist+rank', X, W, dist, [0, 1, 2]),
  };
  for (const rule of RULES) {
    let Rh, sgr = sgh;
    if (rule === 'oracle') { Rh = rho; sgr = sg; } else if (rule === 'diagT') { Rh = mat(n, (i, j) => (i === j ? 1 : 0)); sgr = sg; } else Rh = fitRule(rule, st, dist, hyps[rule]);
    const Kh = mat(n, (i, j) => Rh[i][j] * sgr[i] * sgr[j]);
    const { mu, tau2 } = premium(st, Rh, sgr, 0), muK = premium(st, Rh, sgr, TAU2).mu;   // muK: τ² known
    const err = mu.map((m, j) => m - theta[j]), errK = muK.map((m, j) => m - theta[j]);
    out[rule] = {
      lev: sum(v.map((vi, j) => vi * err[j] ** 2)) / TAU2,
      tot: sum(v.map((vi, j) => vi * err[j])) ** 2 / TAU2,
      rlz: sum(v.map((vi, j) => vi * (mu[j] - nxt[j]))) ** 2 / TAU2,
      levK: sum(v.map((vi, j) => vi * errK[j] ** 2)) / TAU2, totK: sum(v.map((vi, j) => vi * errK[j])) ** 2 / TAU2,
      risk: Math.log(Kn(Kh) / trueRisk), tau2,
      hyp: hyps[rule],
    };
  }
  out.meta = { trueRisk, trueNoise: trueRisk / TAU2 };
  return out;
}

// ---------------------------------------------------------------- driver
const rng = E.rng(158);
const coords = Array.from({ length: J }, () => [rng(), rng()]);
const dist = mat(J, (i, j) => Math.hypot(coords[i][0] - coords[j][0], coords[i][1] - coords[j][1]));
console.log(`S158 structured K: J = ${J}, ${REPS} replicates per cell, τ² = 1, σ0² = ${SIG0}, volumes lognormal sd 1, range R = ${RANGE} of the unit square; fixed cohort locations\n`);
const mean = (a) => sum(a) / a.length, se = (a) => Math.sqrt(sum(a.map((x) => (x - mean(a)) ** 2)) / (a.length * (a.length - 1)));
const geomCache = { dist };
for (const T of TS) {
  console.log(`=== T = ${T} years ===`);
  for (const wi of WS) {
    const world = WORLDS[wi], acc = {};
    for (const r of RULES) acc[r] = { lev: [], tot: [], rlz: [], levK: [], totK: [], risk: [], hyp: [], tau2: [] };
    let nz = [];
    for (let r = 0; r < REPS; r++) {
      const o = replicate(world, T, rng, geomCache);
      nz.push(o.meta.trueNoise);
      for (const rule of RULES) for (const k of ['lev', 'tot', 'rlz', 'levK', 'totK', 'risk', 'tau2', 'hyp']) acc[rule][k].push(o[rule][k]);
    }
    console.log(`${world.name}   (true noise variance of next year's total ≈ ${mean(nz).toFixed(3)} τ²)`);
    console.log('rule        lev    Δ%(se)        tot    Δ%(se)        rlz    Δ%(se)     levK Δ%(se)   totK Δ%(se)    risk: mean(log K̂/K)  rms     τ̂²   hyp');
    for (const rule of RULES) {
      const a = acc[rule], b = acc.diag;
      const d = (k) => { const df = a[k].map((x, i) => 100 * (x - b[k][i]) / mean(b[k])); return `${(100 * mean(a[k]) / mean(b[k]) - 100).toFixed(1).padStart(6)}(${se(df).toFixed(1)})`; };
      const rms = Math.sqrt(mean(a.risk.map((x) => x * x)));
      const hy = ['taper', 'rank', 'dist+rank'].includes(rule) ? mean(a.hyp.map((x) => (rule === 'taper' ? Math.min(THETAS[x], 3) : x))).toFixed(2) : '';
      console.log(`${rule.padEnd(10)} ${mean(a.lev).toFixed(3)} ${d('lev')}   ${mean(a.tot).toFixed(4)} ${d('tot')}   ${mean(a.rlz).toFixed(3)} ${d('rlz')}   ${d('levK')} ${d('totK')}   ${mean(a.risk).toFixed(3).padStart(7)}  ${rms.toFixed(3)}  ${mean(a.tau2).toFixed(2)}  ${hy}`);
    }
    console.log('');
  }
}
