// S163: does the large-n excess of the selection-adjusted hierarchical blend (S157's hierD, Finding 101),
// (2/π)Z²(1 − Z)σ² per cohort over Bühlmann–Straub, hold with unequal volumes and an estimated σ²?
// (Open item of studies/thesis-topics/proposal.tex §Open problems, A3.) Normal levels, normal noise (the formula's world).
// n cohorts, volumes w_j lognormal with log-sd v (mean 1; v = 0 is equal volumes), levels mu_j ~ N(0, τ²),
// data two years of volume w_j/2 each: x_jt = mu_j + e_jt, Var e_jt = 2σ²/w_j, x_j = (x_j1 + x_j2)/2, σ² = 1.
// Score: excess over the posterior mean m + Z_j(x_j − m), Z_j = w_jτ²/(w_jτ² + σ²) (the limit of fitted BS),
// mean over cohorts of (pred − post)², σ² units (= excess MSE over the Bayes rule under normal levels).
// Cut: best two-group split of the sorted x_j for the weighted between sum of squares B* (CutCurse.cutGain),
// group means w-weighted, W = T − B*. df = Σ_j w_j E[g_j e_j]/σ² (CutCurse.cutDf).
// Rules (k = known σ² and the true df, estimated by Monte Carlo over the R draws; f = fitted: σ̂² from the two
// years, Σ w_j (x_j1 − x_j2)²/(4n), and df̂ by parametric bootstrap centred at x̄ + √Ẑ_j(x − x̄), as S157):
//   hierD   Finding 101's rule: Ẑ_G = max(0, 1 − σ²(df − 1)/B*), one Ẑ_w = max(0, 1 − σ²(n − df)/W),
//           β = x̄ + Ẑ_G(g − x̄), pred = β + Ẑ_w(x − β).
//   hierDv  the same with a volume-aware within credibility Ẑ_wj = w_jτ̃²/(w_jτ̃² + σ²),
//           τ̃² = max(0, W − σ²(n − df))/(Σw·(n − df)/n): equal to hierD's Ẑ_w when all w_j = 1.
//   BS      fitted Bühlmann–Straub (moment τ̂², w-weighted mean), a check that the reference is reached.
//   BS1     one Z for every cohort (Z = 1 − σ²(n − 1)/T): the price of ignoring volumes without any cut.
// Theory column: (2/π)Z²(1 − Z) with Z = τ²/(τ² + σ²) (equal volumes, the S157/Finding 101 formula).
// cand: the general large-n form if Ẑ_wj → Z_j: Ẑ_G² · mean_j (1 − Z_j)²(g_j − x̄)² (k: true df, known σ²);
// it is (2/π)Z²(1 − Z)σ² for equal volumes (Ẑ_G → Z, (g − m)² → (2/π)s²).
// Run: node studies/runs/cut-volumes.js [n=4000] [R=60] [B=20] [DFR=10]
'use strict';
const N = +(process.argv[2] || 4000), R = +(process.argv[3] || 60), BOOT = +(process.argv[4] || 20), DFR = +(process.argv[5] || 10);
// mulberry32 (32-bit integer arithmetic; the float LCG of cut-select.js multiplies past 2^53 and loses its low bits)
let seed = 163;
function rand() {
  seed = (seed + 0x6D2B79F5) | 0; let t = seed;
  t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return (((t ^ (t >>> 14)) >>> 0) + 0.5) / 4294967296;
}
function rn() { return Math.sqrt(-2 * Math.log(rand())) * Math.cos(2 * Math.PI * rand()); }
const sum = a => a.reduce((s, v) => s + v, 0);

function wmean(w, x) { let a = 0, b = 0; for (let j = 0; j < x.length; j++) { a += w[j] * x[j]; b += w[j]; } return a / b; }
function bestCut(w, x) {
  const n = x.length, m = wmean(w, x), Wt = sum(w), idx = [...Array(n).keys()].sort((a, b) => x[a] - x[b]);
  let best = -1, bk = 1, cs = 0, cw = 0;
  for (let k = 1; k < n; k++) {
    const j = idx[k - 1]; cs += w[j] * (x[j] - m); cw += w[j];
    const Bk = cs * cs / cw + cs * cs / (Wt - cw);
    if (Bk > best) { best = Bk; bk = k; }
  }
  const lab = new Int8Array(n); idx.forEach((j, r) => lab[j] = r < bk ? 0 : 1);
  const s = [0, 0], ww = [0, 0];
  for (let j = 0; j < n; j++) { s[lab[j]] += w[j] * x[j]; ww[lab[j]] += w[j]; }
  const gm = [s[0] / ww[0], s[1] / ww[1]];
  let T = 0; for (let j = 0; j < n; j++) T += w[j] * (x[j] - m) ** 2;
  const g = new Float64Array(n); for (let j = 0; j < n; j++) g[j] = gm[lab[j]];
  return { m, B: best, T, W: T - best, g };
}
function hierD(w, x, c, s2, df, vol) {
  const n = x.length, ZG = c.B > 0 ? Math.max(0, 1 - s2 * (df - 1) / c.B) : 0;
  const Zw1 = c.W > 0 ? Math.max(0, 1 - s2 * (n - df) / c.W) : 0, tw = Math.max(0, c.W - s2 * (n - df)) / (sum(w) * (n - df) / n);
  return x.map((v, j) => {
    const beta = c.m + ZG * (c.g[j] - c.m), Zw = vol ? w[j] * tw / (w[j] * tw + s2) : Zw1;
    return beta + Zw * (v - beta);
  });
}
function fitTau(w, x, s2) {
  const n = x.length, m = wmean(w, x), Wt = sum(w), W2 = sum(w.map(v => v * v));
  let T = 0; for (let j = 0; j < n; j++) T += w[j] * (x[j] - m) ** 2;
  return { m, T, t2: Math.max(0, (T - (n - 1) * s2) / (Wt - W2 / Wt)) };
}
function bsPred(w, x, s2) {
  const f = fitTau(w, x, s2), Z = w.map(v => v * f.t2 / (v * f.t2 + s2));
  let a = 0, b = 0; for (let j = 0; j < x.length; j++) { a += Z[j] * x[j]; b += Z[j]; }
  const mu = b > 0 ? a / b : f.m; return x.map((v, j) => mu + Z[j] * (v - mu));
}
function bs1Pred(w, x, s2) {
  const n = x.length, f = fitTau(w, x, s2), Z = f.T > 0 ? Math.max(0, 1 - s2 * (n - 1) / f.T) : 0;
  return x.map(v => f.m + Z * (v - f.m));
}
function bootDf(w, x, s2) { // df̂ = Σ w_j mean_b(g*_j e*_j)/σ², x* = centre + e*, Var e*_j = σ²/w_j
  const n = x.length, f = fitTau(w, x, s2), ctr = x.map((v, j) => f.m + Math.sqrt(w[j] * f.t2 / (w[j] * f.t2 + s2)) * (v - f.m));
  let acc = 0;
  for (let b = 0; b < BOOT; b++) {
    const e = w.map(v => Math.sqrt(s2 / v) * rn()), xs = ctr.map((v, j) => v + e[j]), c = bestCut(w, xs);
    for (let j = 0; j < n; j++) acc += w[j] * c.g[j] * e[j];
  }
  return acc / BOOT / s2;
}
function world(v, t2) {
  const w = Array.from({ length: N }, () => Math.exp(v * rn() - v * v / 2));
  const mu = w.map(() => Math.sqrt(t2) * rn());
  const x1 = mu.map((m, j) => m + Math.sqrt(2 / w[j]) * rn()), x2 = mu.map((m, j) => m + Math.sqrt(2 / w[j]) * rn());
  const x = x1.map((a, j) => (a + x2[j]) / 2), e = x.map((a, j) => a - mu[j]);
  let s2h = 0; for (let j = 0; j < N; j++) s2h += w[j] * (x1[j] - x2[j]) ** 2; s2h /= 4 * N;
  return { w, mu, x, e, s2h };
}
const NAMES = ['hierD k', 'hierD f', 'hierDv k', 'hierDv f', 'BS f', 'BS1 f'];
console.log(`S163 n = ${N}, R = ${R}, B = ${BOOT}, df from ${DFR}·R draws; excess over the posterior mean per cohort, σ² = 1 (SE in the last digit or two)`);
console.log(`v     τ²    Z(w=1) theory  ` + NAMES.map(s => s.padStart(9)).join('') + '   cand   df/n  ZG k  Zw k');
for (const v of [0, 0.5, 1]) for (const t2 of [0.25, 1, 2, 4]) {
  seed = 163 + Math.round(1000 * v + 10 * t2);
  const draws = Array.from({ length: R }, () => world(v, t2));
  // true df by Monte Carlo over the draws (noise known in the simulation)
  // (separate draws, DFR per evaluation draw, so the df error is small against the excess)
  let dfs = 0; const cuts = draws.map(d => bestCut(d.w, d.x));
  for (let r = 0; r < DFR * R; r++) { const d = world(v, t2), c = bestCut(d.w, d.x); for (let j = 0; j < N; j++) dfs += d.w[j] * c.g[j] * d.e[j]; }
  const df = dfs / (DFR * R);
  const acc = Array(NAMES.length).fill(0); let zg = 0, zw = 0, cand = 0;
  draws.forEach((d, r) => {
    const c = cuts[r], post = d.x.map((a, j) => d.w[j] * t2 / (d.w[j] * t2 + 1) * a);
    const c2 = bestCut(d.w, d.x), dfh = bootDf(d.w, d.x, d.s2h);
    const preds = [hierD(d.w, d.x, c, 1, df, false), hierD(d.w, d.x, c2, d.s2h, dfh, false),
      hierD(d.w, d.x, c, 1, df, true), hierD(d.w, d.x, c2, d.s2h, dfh, true), bsPred(d.w, d.x, d.s2h), bs1Pred(d.w, d.x, d.s2h)];
    preds.forEach((p, k) => { let s = 0; for (let j = 0; j < N; j++) s += (p[j] - post[j]) ** 2; acc[k] += s / N / R; });
    const ZGk = Math.max(0, 1 - (df - 1) / c.B);
    for (let j = 0; j < N; j++) { const Zj = d.w[j] * t2 / (d.w[j] * t2 + 1); cand += ZGk * ZGk * (1 - Zj) ** 2 * (c.g[j] - c.m) ** 2 / N / R; }
    zg += ZGk / R; zw += Math.max(0, 1 - (N - df) / c.W) / R;
  });
  const Z = t2 / (t2 + 1), th = 2 / Math.PI * Z * Z * (1 - Z);
  console.log(`${v.toFixed(1)}  ${t2.toFixed(2).padStart(5)}  ${Z.toFixed(3)}  ${th.toFixed(4)}  ` + acc.map(a => a.toFixed(4).padStart(9)).join('') +
    `  ${cand.toFixed(4)}  ${(df / N).toFixed(3)}  ${zg.toFixed(3)} ${zw.toFixed(3)}`);
}
