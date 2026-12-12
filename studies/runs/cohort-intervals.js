// S159: per-cohort intervals for the credibility blend, coverage by the cohort's own level, volume and T, under normal,
// lognormal and compound-Poisson-gamma claims (review lead L4, first step; Reluga et al. 2026 "naive interval covers 2-4%").
// World: J = 30 cohorts, volumes w_j = exp(N(0,1) - 1/2) (mean 1), levels theta_j lognormal with mean 1 and variance
// tau² = 0.5 (a positive rate; skewed levels), T years, X_jt = theta_j + e_jt with Var e_jt = sigma²/w_j, sigma² = 2:
//   normal    e = sqrt(sigma²/w) N(0,1)
//   lognormal e = sqrt(sigma²/w) (exp(sN - s²/2) - 1)/sqrt(exp(s²) - 1), s = 1 (skewness ~ 6)
//   cpg       e = (S - w)/w, S = sum of N(w) exponential(1) claims, N ~ Poisson(w): compound Poisson-gamma (shape 1), var 2/w
// The fit never sees the true parameters: Bühlmann-Straub with sigma², tau² estimated from the data (tau² truncated at 0).
// Intervals for theta_j (nominal 95%):
//   naive  blend ± 1.96 sqrt(MSE), MSE = z D + (1-z)² tau²/sum z: the average-over-levels error (Core.Estimates).
//   cond   blend ± c sd, sd² = z²D + (1-z)² tau²/sum z, c = the 95% point of |N(b,1)|, b = (1-z) |theta_j - mu|-estimate / sd,
//          |theta_j - mu|² estimated by max(0, (xbar_j - mu^)² - D) (the SURE bias term of handbook result 22): conditional-bias-aware.
//   pboot  parametric bootstrap (Chatterjee-Lahiri-Li style): theta* ~ N(mu^, tau^²), X* normal noise, refit, error quantiles
//          of (blend* - theta*_j) cohort by cohort; interval blend - [q97.5, q2.5].
//   rboot  the same with the year noise resampled from the pooled standardized within-cohort residuals (skew-aware noise).
//   csi    split-conformal shrinkage interval (Zhang & Tuoto 2026, adapted to unequal D_j): for each cohort, 10 random other
//          cohorts give the centre m, the other 19 calibrate max |xbar_i - m|/sqrt(D_i) = q; interval (xbar_j + m)/2 ± q sqrt(D_j)/2.
// Output: coverage, share of misses where theta_j is ABOVE the interval (underpricing side), mean half-width, by world and T;
// at T = 5 by the cohort's true level bin (xi = (theta - 1)/tau) and volume bin; rate of blend < (1-x) theta (x = 10%, 25%).
// Run: node studies/runs/cohort-intervals.js [R=1000] [B=200]
'use strict';
const R = +(process.argv[2] || 1000), B = +(process.argv[3] || 200), J = 30, TAU2 = 0.5, SIG2 = 2, ALPHA = 0.05;
let st = 159;
function rand() { st = (st + 0x6D2B79F5) | 0; let t = Math.imul(st ^ (st >>> 15), 1 | st); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return (((t ^ (t >>> 14)) >>> 0) + 0.5) / 4294967296; }
function rn() { return Math.sqrt(-2 * Math.log(rand())) * Math.cos(2 * Math.PI * rand()); }
function pois(l) { const L = Math.exp(-l); let k = 0, p = 1; do { k++; p *= rand(); } while (p > L); return k - 1; }
function erf(x) { const s = Math.sign(x); x = Math.abs(x); const t = 1 / (1 + 0.3275911 * x);
  return s * (1 - (((((1.061405429 * t - 1.453152027) * t) + 1.421413741) * t - 0.284496736) * t + 0.254829592) * t * Math.exp(-x * x)); }
const Phi = x => 0.5 * (1 + erf(x / Math.SQRT2));
function cva(b) { let lo = 1.96, hi = 1.96 + b + 4; for (let i = 0; i < 40; i++) { const c = (lo + hi) / 2; (Phi(c - b) - Phi(-c - b) < 1 - ALPHA) ? lo = c : hi = c; } return (lo + hi) / 2; }
const S_LN = 1, LN_NORM = Math.sqrt(Math.exp(S_LN * S_LN) - 1);
function noise(world, w) {
  if (world === 'normal') return Math.sqrt(SIG2 / w) * rn();
  if (world === 'lognormal') return Math.sqrt(SIG2 / w) * (Math.exp(S_LN * rn() - S_LN * S_LN / 2) - 1) / LN_NORM;
  const N = pois(w); let p = 1; for (let i = 0; i < N; i++) p *= rand();
  return ((N ? -Math.log(p) : 0) - w) / w;                       // mean 0, variance 2/w
}
// Bühlmann-Straub fit; X[j][t], volumes w[j] per year.
function fit(X, w, T) {
  const xb = X.map(r => r.reduce((a, b) => a + b, 0) / T), W = w.map(v => v * T);
  let ss = 0; for (let j = 0; j < J; j++) for (let t = 0; t < T; t++) ss += w[j] * (X[j][t] - xb[j]) ** 2;
  const s2 = ss / (J * (T - 1)), Wt = W.reduce((a, b) => a + b, 0), xw = xb.reduce((a, v, j) => a + W[j] * v, 0) / Wt;
  const W2 = W.reduce((a, v) => a + v * v, 0), Q = xb.reduce((a, v, j) => a + W[j] * (v - xw) ** 2, 0);
  const tau2 = Math.max(1e-6, (Q - (J - 1) * s2) / (Wt - W2 / Wt));
  const D = W.map(v => s2 / v), z = D.map(d => tau2 / (tau2 + d)), Sz = z.reduce((a, b) => a + b, 0);
  const mu = z.reduce((a, v, j) => a + v * xb[j], 0) / Sz;
  return { xb, W, s2, tau2, D, z, Sz, mu, blend: z.map((v, j) => v * xb[j] + (1 - v) * mu) };
}
const q = (a, p) => { const s = a.slice().sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.max(0, Math.round(p * (s.length - 1))))]; };
function bootErrs(f, w, T, resid) {                              // per cohort, B errors blend* - theta*
  const E = Array.from({ length: J }, () => new Array(B));
  for (let b = 0; b < B; b++) {
    const th = [], X = [];
    for (let j = 0; j < J; j++) {
      th.push(f.mu + Math.sqrt(f.tau2) * rn()); const r = [];
      for (let t = 0; t < T; t++) r.push(th[j] + (resid ? resid[Math.floor(rand() * resid.length)] / Math.sqrt(w[j]) : Math.sqrt(f.s2 / w[j]) * rn()));
      X.push(r);
    }
    const g = fit(X, w, T); for (let j = 0; j < J; j++) E[j][b] = g.blend[j] - th[j];
  }
  return E;
}
function intervals(f, X, w, T) {
  const out = { naive: [], cond: [], pboot: [], rboot: [], csi: [] };
  const resid = []; for (let j = 0; j < J; j++) for (let t = 0; t < T; t++) resid.push((X[j][t] - f.xb[j]) * Math.sqrt(w[j]) * Math.sqrt(T / (T - 1)));
  const Ep = bootErrs(f, w, T, null), Er = bootErrs(f, w, T, resid);
  for (let j = 0; j < J; j++) {
    const z = f.z[j], D = f.D[j], v0 = (1 - z) ** 2 * f.tau2 / f.Sz, c = f.blend[j];
    const h = 1.96 * Math.sqrt(z * D + v0); out.naive.push([c - h, c + h]);
    const sd = Math.sqrt(z * z * D + v0), b = (1 - z) * Math.sqrt(Math.max(0, (f.xb[j] - f.mu) ** 2 - D)) / sd, hc = cva(b) * sd;
    out.cond.push([c - hc, c + hc]);
    out.pboot.push([c - q(Ep[j], 1 - ALPHA / 2), c - q(Ep[j], ALPHA / 2)]);
    out.rboot.push([c - q(Er[j], 1 - ALPHA / 2), c - q(Er[j], ALPHA / 2)]);
    const others = [...Array(J).keys()].filter(i => i !== j);
    for (let i = others.length - 1; i > 0; i--) { const k = Math.floor(rand() * (i + 1)); [others[i], others[k]] = [others[k], others[i]]; }
    const tr = others.slice(0, 10), ca = others.slice(10);
    const m = tr.reduce((a, i) => a + f.W[i] * f.xb[i], 0) / tr.reduce((a, i) => a + f.W[i], 0);
    const qq = Math.max(...ca.map(i => Math.abs(f.xb[i] - m) / Math.sqrt(f.D[i])));
    out.csi.push([(f.xb[j] + m) / 2 - qq * Math.sqrt(D) / 2, (f.xb[j] + m) / 2 + qq * Math.sqrt(D) / 2]);
  }
  return out;
}
const METHODS = ['naive', 'cond', 'pboot', 'rboot', 'csi'];
const LB = ['low', 'central', 'upper', 'extreme'], VB = ['small w<.4', 'mid', 'large w>1.2'];
const lbin = xi => xi < -0.5 ? 0 : xi <= 0.5 ? 1 : xi <= 1.5 ? 2 : 3, vbin = v => v < 0.4 ? 0 : v <= 1.2 ? 1 : 2;
const acc = {};
function A(key) { return acc[key] || (acc[key] = { n: 0, cov: 0, above: 0, wid: 0, u10: 0, u25: 0 }); }
const WORLDS = ['normal', 'lognormal', 'cpg'], TS = [3, 5, 10];
for (const world of WORLDS) for (const T of TS) {
  const rr = world === 'cpg' && T === 3 ? R : R;
  for (let rep = 0; rep < rr; rep++) {
    const w = [], th = [];
    for (let j = 0; j < J; j++) { w.push(Math.exp(rn() - 0.5)); const s = Math.log(1 + TAU2); th.push(Math.exp(Math.sqrt(s) * rn() - s / 2)); }
    const X = th.map((t, j) => Array.from({ length: T }, () => t + noise(world, w[j])));
    const f = fit(X, w, T), iv = intervals(f, X, w, T);
    for (let j = 0; j < J; j++) {
      const lb = lbin((th[j] - 1) / Math.sqrt(TAU2)), vb = vbin(w[j]);
      for (const m of METHODS) {
        const [lo, hi] = iv[m][j];
        for (const key of [`${world}|${T}|${m}|all`, `${world}|${T}|${m}|L${lb}`, `${world}|${T}|${m}|V${vb}`]) {
          const a = A(key); a.n++; a.cov += (lo <= th[j] && th[j] <= hi) ? 1 : 0; a.above += th[j] > hi ? 1 : 0; a.wid += (hi - lo) / 2;
        }
      }
      for (const key of [`${world}|${T}|blend|all`, `${world}|${T}|blend|L${lb}`, `${world}|${T}|blend|V${vb}`]) {
        const a = A(key); a.n++; a.u10 += f.blend[j] < 0.9 * th[j] ? 1 : 0; a.u25 += f.blend[j] < 0.75 * th[j] ? 1 : 0;
      }
    }
  }
}
const pc = x => (100 * x).toFixed(1).padStart(5);
console.log(`S159 cohort intervals: R=${R} reps x J=${J} cohorts, B=${B}; nominal coverage 95%. cov% (share of cohorts with theta ABOVE the interval, i.e. underpriced side; mean half-width)`);
for (const world of WORLDS) {
  console.log(`\n== ${world}: overall by T`);
  console.log('T   ' + METHODS.map(m => m.padEnd(22)).join(''));
  for (const T of TS) console.log(String(T).padEnd(4) + METHODS.map(m => { const a = acc[`${world}|${T}|${m}|all`]; return `${pc(a.cov / a.n)} (${pc(a.above / a.n)}; ${(a.wid / a.n).toFixed(2)})`.padEnd(22); }).join(''));
  console.log(`-- ${world}, T=5 by the cohort's true level bin (xi = (theta-1)/tau)`);
  for (let l = 0; l < 4; l++) console.log(LB[l].padEnd(8) + ('n=' + acc[`${world}|5|naive|L${l}`].n).padEnd(8) + METHODS.map(m => { const a = acc[`${world}|5|${m}|L${l}`]; return `${pc(a.cov / a.n)} (${pc(a.above / a.n)}; ${(a.wid / a.n).toFixed(2)})`.padEnd(22); }).join(''));
  console.log(`-- ${world}, T=5 by volume`);
  for (let v = 0; v < 3; v++) console.log(VB[v].padEnd(12) + ('n=' + acc[`${world}|5|naive|V${v}`].n).padEnd(8) + METHODS.map(m => { const a = acc[`${world}|5|${m}|V${v}`]; return `${pc(a.cov / a.n)} (${pc(a.above / a.n)}; ${(a.wid / a.n).toFixed(2)})`.padEnd(22); }).join(''));
}
console.log('\n== Underpricing by the blend itself: share of cohorts with blend < 0.9 theta | blend < 0.75 theta');
console.log('world      T  ' + ['all', ...LB.map(l => 'L:' + l)].map(s => s.padEnd(16)).join(''));
for (const world of WORLDS) for (const T of TS) console.log(world.padEnd(10) + String(T).padEnd(3) + ['all', ...LB.map((_, l) => 'L' + l)].map(k => { const a = acc[`${world}|${T}|blend|${k}`]; return `${pc(a.u10 / a.n)} | ${pc(a.u25 / a.n)}`.padEnd(16); }).join(''));
