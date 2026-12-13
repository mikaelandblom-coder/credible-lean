// S162. Gluck's Generalized Cape Cod (fixed weights λ^|i−k|, Taylor 2026 eq. 7.11) against the BLUP of a random-walk level
// from chain-ladder row ultimates (PLAN-ultimates, Pending from literature; literature §10bv; Findings 89, 97, 104).
//
// World. Accident years i = 1..N (N = current, age 1). Level (loss ratio) L_i = mu + sum_{s<=i} eta_s, Var eta = q (random walk,
//   mu = 1 unknown to the predictors). Cells: increments X_{i,k} = L_i d_k + sqrt(v d_k) z (normal; only the moments matter),
//   d_k ∝ r^k (k = 0..N-1), sum 1: development speed r = 0.3 fast, 0.5 medium, 0.75 slow; p_i = cumulative share at age N-i+1.
//   v = noise variance of a mature year's CL loss ratio (so year i's CL noise is v/p_i, volume w·p of Finding 89).
// Observations: y_i = CL ultimate loss ratio from the triangle with the factors ESTIMATED (volume-weighted), so the error
//   y_i − L_i carries the shared-factor covariance of Finding 97.
// Error covariance R (the "true moments" of the BLUP): Monte Carlo covariance of y − L in the world with q = 0 (level part of the
//   numerators is 0, Finding 89 §5, so R does not depend on the level path to first order; the full-world MC below tests it).
// Predictors of L_k, k = N, N-1, N-2 (weights d, sum 1, unbiased for mu):
//   a  Gluck: d_i ∝ λ^|i−k| (renormalized at the ends), λ = (1 + 2κ − sqrt(1+4κ))/(2κ), κ = σ²/q with σ² = v (mature-year noise)
//   a2 the same with σ² = mean_i v/p_i (the average noise of the column of CL ultimates)
//   b  BLUP, unknown mean, true moments K = q·min(i,j) + R (Models/KalmanMean, Finding 104)
//   c  Cape Cod: d_i ∝ p_i (Σ reported / Σ used-up premium), the same for every k
//   d  chain ladder: d = e_k
// Exact price of fixed weights (Core.predMse_eq_blup_add): MSE(d) = MSE(b) + (d − d*)' K (d − d*), printed as "formula" next to MC.
// Run: node studies/runs/gluck-gcc.js [draws] [Rdraws]   (default 4000 20000)
'use strict';
const E = require('../../app/engine.js');
const draws = +process.argv[2] || 4000, Rdraws = +process.argv[3] || 20000;
const Ns = [8, 12, 20], speeds = [['fast', 0.3], ['medium', 0.5], ['slow', 0.75]], kappas = [0.25, 1, 4, 16];
const q = 0.05 * 0.05, MU = 1;

function pattern(N, r) {
  const d = Array.from({ length: N }, (_, k) => Math.pow(r, k)), s = d.reduce((a, b) => a + b, 0);
  return d.map((x) => x / s);
}
// one triangle -> CL loss ratios y_1..N and the levels
function drawY(N, d, cum, v, L, rnd) {
  const age = (i) => N - i + 1; // year i (1-based) has ages 1..age(i)
  const C = []; // cumulative cells
  for (let i = 1; i <= N; i++) {
    const row = []; let c = 0;
    for (let k = 0; k < age(i); k++) { c += L[i - 1] * d[k] + Math.sqrt(v * d[k]) * rnd.normal(); row.push(c); }
    C.push(row);
  }
  const f = [];
  for (let a = 1; a < N; a++) { // factor from age a to a+1, years with age >= a+1: i <= N - a
    let num = 0, den = 0;
    for (let i = 1; i <= N - a; i++) { num += C[i - 1][a]; den += C[i - 1][a - 1]; }
    f.push(num / den);
  }
  const y = new Array(N);
  for (let i = 1; i <= N; i++) {
    let u = C[i - 1][age(i) - 1];
    for (let a = age(i); a < N; a++) u *= f[a - 1];
    y[i - 1] = u;
  }
  return y;
}
function covMat(N, q, R) { return Array.from({ length: N }, (_, i) => Array.from({ length: N }, (_, j) => q * Math.min(i + 1, j + 1) + R[i][j])); }
function blupW(K, lvec) { // unbiased for the unknown mean: d* = K^-1 l + K^-1 1 (1 - 1'K^-1 l)/(1'K^-1 1)
  const N = lvec.length, a = E.solve(K, lvec), b = E.solve(K, new Array(N).fill(1));
  const sa = a.reduce((s, x) => s + x, 0), sb = b.reduce((s, x) => s + x, 0), g = (1 - sa) / sb;
  return a.map((x, i) => x + g * b[i]);
}
const quad = (K, x, y) => { let s = 0; for (let i = 0; i < x.length; i++) for (let j = 0; j < y.length; j++) s += x[i] * K[i][j] * y[j]; return s; };
const mseFormula = (K, d, lvec, vk) => quad(K, d, d) - 2 * d.reduce((s, x, i) => s + x * lvec[i], 0) + vk;
const lam = (kap) => (1 + 2 * kap - Math.sqrt(1 + 4 * kap)) / (2 * kap);
function gluckW(N, k, la) { const w = Array.from({ length: N }, (_, i) => Math.pow(la, Math.abs(i + 1 - k))), s = w.reduce((a, b) => a + b, 0); return w.map((x) => x / s); }

console.log(`S162 Gluck GCC vs BLUP. q = ${q} (sd 0.05 per year), mu = 1, draws ${draws}, R draws ${Rdraws}. Entries: excess MSE over the BLUP (b), % (MC | formula); BLUP's own MSE in units of q in brackets.`);
for (const N of Ns) for (const [sname, r] of speeds) {
  const d = pattern(N, r); const cum = d.map((_, k) => d.slice(0, k + 1).reduce((a, b) => a + b, 0));
  const p = Array.from({ length: N }, (_, i) => cum[N - i - 1]);
  console.log(`\nN = ${N}, speed ${sname} (r = ${r}), current-year p = ${p[N - 1].toFixed(3)}, p of the year before = ${p[N - 2].toFixed(3)}`);
  console.log('  κ    k     λ     [BLUP/q]  |   Gluck(a)    Gluck(a2)   CapeCod(c)   CL(d)   (MC | formula)');
  for (const kap of kappas) {
    const v = kap * q;
    // R by MC in the q = 0 world
    const rr = E.rng(1000 + N * 7 + Math.round(r * 100) + Math.round(kap * 10));
    const R = Array.from({ length: N }, () => new Array(N).fill(0)), mE = new Array(N).fill(0), L0 = new Array(N).fill(MU);
    for (let t = 0; t < Rdraws; t++) { const y = drawY(N, d, cum, v, L0, rr); for (let i = 0; i < N; i++) { const e = y[i] - MU; mE[i] += e; for (let j = 0; j < N; j++) R[i][j] += e * (y[j] - MU); } }
    for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) R[i][j] = R[i][j] / Rdraws - (mE[i] / Rdraws) * (mE[j] / Rdraws);
    const K = covMat(N, q, R);
    const sig2avg = p.reduce((s, x) => s + v / x, 0) / N;
    const cc = (() => { const s = p.reduce((a, b) => a + b, 0); return p.map((x) => x / s); })();
    const sets = [N, N - 1, N - 2].map((k) => {
      const lvec = Array.from({ length: N }, (_, i) => q * Math.min(i + 1, k));
      const dB = blupW(K, lvec);
      const preds = { b: dB, a: gluckW(N, k, lam(kap)), a2: gluckW(N, k, lam(sig2avg / q)), c: cc, d: Array.from({ length: N }, (_, i) => (i + 1 === k ? 1 : 0)) };
      return { k, lvec, preds, mseF: Object.fromEntries(Object.entries(preds).map(([n, w]) => [n, mseFormula(K, w, lvec, q * k)])) };
    });
    // full-world MC with the random-walk level
    const rm = E.rng(5000 + N * 13 + Math.round(r * 100) + Math.round(kap * 10));
    const mc = sets.map(() => ({ a: 0, a2: 0, b: 0, c: 0, d: 0 }));
    for (let t = 0; t < draws; t++) {
      const L = []; let lv = MU; for (let i = 0; i < N; i++) { lv += Math.sqrt(q) * rm.normal(); L.push(lv); }
      const y = drawY(N, d, cum, v, L, rm);
      sets.forEach((S, si) => { const tgt = L[S.k - 1]; for (const n of Object.keys(mc[si])) { let pr = 0; const w = S.preds[n]; for (let i = 0; i < N; i++) pr += w[i] * y[i]; mc[si][n] += (pr - tgt) ** 2; } });
    }
    sets.forEach((S, si) => {
      const b = mc[si].b / draws, bF = S.mseF.b, ex = (n) => `${((mc[si][n] / draws / b - 1) * 100).toFixed(0).padStart(5)}|${((S.mseF[n] / bF - 1) * 100).toFixed(0).padStart(4)}`;
      console.log(`  ${String(kap).padEnd(5)} N${si ? '-' + si : '  '} ${lam(kap).toFixed(2)}  [${(b / q).toFixed(2)}|${(bF / q).toFixed(2)}]  ${ex('a')}   ${ex('a2')}   ${ex('c')}   ${ex('d')}`);
    });
  }
}

// Control (formula only): homoscedastic noise v, no pattern error (K = q min + v I): the excess of Gluck's weights that is left is the
// finite-series edge effect (unknown start, renormalized kernel) alone; the rest of the table is heteroscedasticity and shared-factor error.
console.log('\nControl, homoscedastic noise v = κq, no pattern error: excess of Gluck (a) over the BLUP, % (formula), k = N, N-1, N-2');
for (const N of Ns) for (const kap of kappas) {
  const v = kap * q, R = Array.from({ length: N }, (_, i) => Array.from({ length: N }, (_, j) => (i === j ? v : 0))), K = covMat(N, q, R);
  const ex = [N, N - 1, N - 2].map((k) => { const lv = Array.from({ length: N }, (_, i) => q * Math.min(i + 1, k)), dB = blupW(K, lv), dA = gluckW(N, k, lam(kap)); return (mseFormula(K, dA, lv, q * k) / mseFormula(K, dB, lv, q * k) - 1) * 100; });
  console.log(`  N = ${String(N).padEnd(2)} κ = ${String(kap).padEnd(5)} ${ex.map((x) => x.toFixed(1).padStart(6)).join(' ')}`);
}
