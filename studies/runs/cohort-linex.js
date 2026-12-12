// S160: the LINEX premium of the blend given the cohort's level (review lead L4, second step; Finding 106,
// Credibility/LinexNormal.lean). Same worlds as S159 (studies/runs/cohort-intervals.js): J = 30 cohorts, volumes
// w_j = exp(N(0,1) - 1/2), levels theta_j lognormal with mean 1 and variance tau² = 0.5, T years, X_jt = theta_j + e_jt,
// Var e_jt = sigma²/w_j, sigma² = 2; normal, lognormal (skewness ~ 6) and compound Poisson-gamma noise.
// The fit never sees the true parameters: Bühlmann-Straub with sigma², tau² estimated (tau² truncated at 0).
// Loss: LINEX on the shortfall e = theta - premium, linex_a(e) = exp(a e) - a e - 1, a = 2 (underpricing costs
// exponentially). Premiums (all fitted unless marked):
//   avg    blend + a MSE/2, MSE = z D + (1-z)² tau²/sum z: the average-case loading (LinexNormal.linex_average_le).
//   grow   blend + a MSEc/2, MSEc = z²D + (1-z)² max(0, (xbar - mu^)² - D) + (1-z)² tau²/sum z: a/2 times the SURE
//          estimate of the error given the level (handbook result 22), so the loading grows with |xbar - mu^|.
//   raw    xbar + a D/2: no shrinkage (weight 1), the extreme of a loading that grows with xbar - mu^ (signed).
//   oracle blend + (1-z)(theta - mu^) + a z²D/2: the best loading for the level (LinexNormal.linex_given_level_le);
//          needs theta, infeasible, a lower bound.
// Levels: lognormal as in S159 (skewed, upper tail) and, to match the theorem's assumption, normal N(1, tau²).
// Output: by levels, noise and T, mean LINEX loss and underpricing rate (premium < theta), overall and at T = 5 by the
// cohort's true level bin (xi = (theta - 1)/tau: low < -0.5, central, upper (0.5, 1.5], extreme > 1.5), plus the mean
// premium - theta (overpricing) for avg | grow. The mean LINEX loss is dominated by a few deeply underpriced cohorts, so
// it moves between runs; the median loss is printed too.
// First a check of the Lean formulas with known parameters (normal noise and levels).
// Run: node studies/runs/cohort-linex.js [R=2000] [a=2]
'use strict';
const R = +(process.argv[2] || 2000), AL = +(process.argv[3] || 2), J = 30, TAU2 = 0.5, SIG2 = 2;
let st = 160;
function rand() { st = (st + 0x6D2B79F5) | 0; let t = Math.imul(st ^ (st >>> 15), 1 | st); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return (((t ^ (t >>> 14)) >>> 0) + 0.5) / 4294967296; }
function rn() { return Math.sqrt(-2 * Math.log(rand())) * Math.cos(2 * Math.PI * rand()); }
function pois(l) { const L = Math.exp(-l); let k = 0, p = 1; do { k++; p *= rand(); } while (p > L); return k - 1; }
const linex = (a, e) => Math.exp(a * e) - a * e - 1;
const S_LN = 1, LN_NORM = Math.sqrt(Math.exp(S_LN * S_LN) - 1);
function noise(world, w) {
  if (world === 'normal') return Math.sqrt(SIG2 / w) * rn();
  if (world === 'lognormal') return Math.sqrt(SIG2 / w) * (Math.exp(S_LN * rn() - S_LN * S_LN / 2) - 1) / LN_NORM;
  const N = pois(w); let p = 1; for (let i = 0; i < N; i++) p *= rand();
  return ((N ? -Math.log(p) : 0) - w) / w;
}
function fit(X, w, T) {
  const xb = X.map(r => r.reduce((a, b) => a + b, 0) / T), W = w.map(v => v * T);
  let ss = 0; for (let j = 0; j < J; j++) for (let t = 0; t < T; t++) ss += w[j] * (X[j][t] - xb[j]) ** 2;
  const s2 = ss / (J * (T - 1)), Wt = W.reduce((a, b) => a + b, 0), xw = xb.reduce((a, v, j) => a + W[j] * v, 0) / Wt;
  const W2 = W.reduce((a, v) => a + v * v, 0), Q = xb.reduce((a, v, j) => a + W[j] * (v - xw) ** 2, 0);
  const tau2 = Math.max(1e-6, (Q - (J - 1) * s2) / (Wt - W2 / Wt));
  const D = W.map(v => s2 / v), z = D.map(d => tau2 / (tau2 + d)), Sz = z.reduce((a, b) => a + b, 0);
  const mu = z.reduce((a, v, j) => a + v * xb[j], 0) / Sz;
  return { xb, D, z, Sz, mu, tau2, blend: z.map((v, j) => v * xb[j] + (1 - v) * mu) };
}

// --- 1. Check of the Lean formulas (known parameters, normal noise): given theta, E linex = a²z²D/2 + linex_1(a(l* - l)).
{
  const a = AL, D = 0.8, tau2 = TAU2, m = 1, z = tau2 / (tau2 + D), N = 400000;
  console.log(`S160 check of LinexNormal (known parameters, x ~ N(theta, D), D = ${D}, tau² = ${tau2}, z = ${z.toFixed(3)}, a = ${a}, N = ${N})`);
  console.log('xi      l*      MC loss(l*)  formula   MC excess(avg)  formula');
  for (const xi of [-1, 0, 1, 2, 3]) {
    const th = m + xi * Math.sqrt(tau2), ls = (1 - z) * (th - m) + a * z * z * D / 2, la = a * z * D / 2;
    let s1 = 0, s2 = 0;
    for (let i = 0; i < N; i++) { const x = th + Math.sqrt(D) * rn(), b = z * x + (1 - z) * m; s1 += linex(a, th - b - ls); s2 += linex(a, th - b - la); }
    const f1 = a * a * z * z * D / 2, f2 = linex(1, a * (1 - z) * (th - m - a * z * D / 2));
    console.log(`${String(xi).padEnd(8)}${ls.toFixed(3).padEnd(8)}${(s1 / N).toFixed(4).padEnd(13)}${f1.toFixed(4).padEnd(10)}${((s2 - s1) / N).toFixed(4).padEnd(16)}${f2.toFixed(4)}`);
  }
  let s = 0; const M = 400000;                         // average over theta ~ N(m, tau²): a² zD/2
  for (let i = 0; i < M; i++) { const th = m + Math.sqrt(tau2) * rn(), x = th + Math.sqrt(D) * rn(); s += linex(a, th - (z * x + (1 - z) * m) - a * z * D / 2); }
  console.log(`average over levels, avg loading: MC ${(s / M).toFixed(4)}, formula a² zD/2 = ${(a * a * z * D / 2).toFixed(4)}\n`);
}

// --- 2. The S159 worlds, fitted parameters.
const P = ['avg', 'grow', 'raw', 'oracle'], LB = ['low', 'central', 'upper', 'extreme'];
const lbin = xi => xi < -0.5 ? 0 : xi <= 0.5 ? 1 : xi <= 1.5 ? 2 : 3;
const acc = {};
const A = k => acc[k] || (acc[k] = { n: 0, loss: 0, under: 0, over: 0, L: [] });
const LEVELS = ['lognormal', 'normal'], WORLDS = ['normal', 'lognormal', 'cpg'], TS = [3, 5, 10];
for (const lev of LEVELS) for (const world0 of WORLDS) for (const T of TS) for (let rep = 0; rep < R; rep++) {
  const world = world0, key = `${lev}|${world}`;
  const w = [], th = [];
  for (let j = 0; j < J; j++) { w.push(Math.exp(rn() - 0.5)); const s = Math.log(1 + TAU2); th.push(lev === 'normal' ? 1 + Math.sqrt(TAU2) * rn() : Math.exp(Math.sqrt(s) * rn() - s / 2)); }
  const X = th.map((t, j) => Array.from({ length: T }, () => t + noise(world, w[j])));
  const f = fit(X, w, T);
  for (let j = 0; j < J; j++) {
    const z = f.z[j], D = f.D[j], v0 = (1 - z) ** 2 * f.tau2 / f.Sz, b = f.blend[j];
    const prem = {
      avg: b + AL * (z * D + v0) / 2,
      grow: b + AL * (z * z * D + (1 - z) ** 2 * Math.max(0, (f.xb[j] - f.mu) ** 2 - D) + v0) / 2,
      raw: f.xb[j] + AL * D / 2,
      oracle: b + (1 - z) * (th[j] - f.mu) + AL * z * z * D / 2,
    };
    const lb = lbin((th[j] - 1) / Math.sqrt(TAU2));
    for (const p of P) for (const k of [`${key}|${T}|${p}|all`, `${key}|${T}|${p}|L${lb}`]) {
      const a = A(k), e = th[j] - prem[p], l = linex(AL, e); a.n++; a.loss += l; a.L.push(l); a.under += e > 0 ? 1 : 0; a.over -= e;
    }
  }
}
const f2 = x => x.toFixed(3).padStart(7), pc = x => (100 * x).toFixed(1).padStart(5);
const med = a => { const v = a.L.slice().sort((x, y) => x - y); return v[v.length >> 1]; };
const cell = k => { const a = acc[k]; return `${f2(a.loss / a.n)} ${f2(med(a))} ${pc(a.under / a.n)}%`; };
console.log(`S160 LINEX premium (a = ${AL}): R=${R} reps x J=${J} cohorts. Cell: mean | median LINEX loss of theta - premium, underpricing rate (premium < theta)`);
for (const lev of LEVELS) for (const world of WORLDS) {
  const key = `${lev}|${world}`;
  console.log(`\n== levels ${lev}, noise ${world}: overall by T`);
  console.log('T   ' + P.map(p => p.padEnd(26)).join(''));
  for (const T of TS) console.log(String(T).padEnd(4) + P.map(p => cell(`${key}|${T}|${p}|all`).padEnd(26)).join(''));
  console.log(`-- T=5 by the cohort's true level bin (xi = (theta-1)/tau); last column: mean premium - theta, avg | grow`);
  for (let l = 0; l < 4; l++) {
    const ra = acc[`${key}|5|avg|L${l}`], rg = acc[`${key}|5|grow|L${l}`];
    console.log(LB[l].padEnd(8) + ('n=' + ra.n).padEnd(8) + P.map(p => cell(`${key}|5|${p}|L${l}`).padEnd(26)).join('') + `${(ra.over / ra.n).toFixed(2)} | ${(rg.over / rg.n).toFixed(2)}`);
  }
}
