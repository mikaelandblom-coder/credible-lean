// S150: the multivariate Hertig lognormal model (Merz-Wuethrich-Hashorva; literature.md 10bn)
// with a cross-cohort block in the parameter covariance T, against Finding 91's pooled pattern.
// Cohorts j, accident years t = 0 (oldest) .. T-1 (ages a_t = T - t), development positions
// k = 0 .. T-1, one-line triangles:  C_{j,t,k} = C_{j,t,k-1} exp(xi_{j,t,k}),  C_{j,t,-1} = w,
//   xi | Theta ~ N(A Theta, Sigma) (cells independent given Theta),  Theta ~ N(mu, T).
// Theta = (theta_{j,k}), k = 1..T-1 the log link ratios of cohort j (shared by all its accident
// years: that is how the model ties years together). T = tau_k^2 (I + r (11' - I)) per k:
// r = 0 is the diagonal T of Delong-Szatkowski; r > 0 is the cross-cohort block. Sigma is set so
// that the pooled chain-ladder pattern error has exactly S143's variance (sigma_k^2 =
// s2/(w m^2) (1/Y_{k-1} - 1/Y_k)); tau_k^2 = that variance for J = 2 pooled, so the common
// factor has S143's size. Only second-moment statements are checked; normal noise is the model.
// Three outputs per scenario (across draws, per accident year): the CL loss ratios mu^ = C_obs/(w p^)
// (what a fit sees), the realised ultimate loss ratios L = C_{T-1}/w (the truth), and the
// prediction error mu^ - L. Then the fits on mu^: the Handbook shock estimator C^_12 (res:shock_est)
// and rho^ = C^_12/sqrt(C^_11 C^_22) (diagonals by the two-weighting system, weights 1 and p^).
// First-order predictions m^2 * (linear form in Theta + pooled estimation noise) are printed too.
// Run: node studies/runs/mwh-shared-T.js [draws]
'use strict';
const N = +(process.argv[2] || 20000);
let seed = 20261209;
function rnd() {
  seed = (seed + 0x6D2B79F5) | 0; let t = seed;
  t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}
function gauss() { let u = 0; while (u === 0) u = rnd(); return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * rnd()); }

function run({ name, Y, J, m, w, s2, r, pooled, kappa = 1 }) {
  const T = Y.length, age = t => T - t;
  // sigma_k^2 (noise of log link ratio k: position k-1 -> k), sigma_0^2 (first column)
  const sig2 = [s2 / (w * m * m * Y[0])];
  for (let k = 1; k < T; k++) sig2.push(s2 / (w * m * m) * (1 / Y[k - 1] - 1 / Y[k]));
  const nk = k => T - k;                                      // rows entering f^_k per cohort
  const tau2 = sig2.map((v, k) => k === 0 ? 0 : kappa * v / (2 * nk(k)));  // = S143's Gamma increment, J = 2 pooled
  const th = sig2.map((v, k) => k === 0 ? Math.log(w * m * Y[0]) - v / 2
    : Math.log(Y[k] / Y[k - 1]) - v / 2 - tau2[k] / 2);
  // first-order predictions (log scale x m^2): linear forms c(j,t) on theta_{i,k}, k >= 1
  const coef = (j, t, mode) => { const c = [...Array(J)].map(() => new Array(T).fill(0));   // c[i][k]
    for (let k = 1; k < T; k++) for (let i = 0; i < J; i++) {
      const obs = k < age(t);
      let v = 0;
      if (mode === 'L') v = i === j ? 1 : 0;
      else if (obs || !pooled) v = i === j ? 1 : 0;
      else v = 1 / J;
      if (mode === 'err') v -= (i === j ? 1 : 0);
      c[i][k] = v; }
    return c; };
  const thetaCov = (c1, c2) => { let s = 0;
    for (let k = 1; k < T; k++) for (let i = 0; i < J; i++) for (let i2 = 0; i2 < J; i2++)
      s += c1[i][k] * c2[i2][k] * tau2[k] * (i === i2 ? 1 : r);
    return s; };
  const noiseCov = (t, u) => { if (!pooled) return 0;           // pooled estimation noise: common to all cohorts
    let s = 0; for (let k = Math.max(age(t), age(u)); k < T; k++) s += sig2[k] / (J * nk(k)); return s; };
  const pred = (t, u, mode) => m * m * (thetaCov(coef(0, t, mode), coef(1, u, mode)) + (mode === 'L' ? 0 : noiseCov(t, u)));
  // accumulators for years t0 = oldest, mid, newest
  // predicted E C^_12 (equal weights a): sum_t (e_t - a)' P (e_t - a) / sum_t d_t, P_tu = first-order cross-cov of mu^
  let predC = 0;
  { const P = [...Array(T)].map((_, t) => [...Array(T)].map((_, u) => pred(t, u, 'mu')));
    for (let t = 0; t < T; t++) for (let u = 0; u < T; u++) for (let v = 0; v < T; v++)
      predC += ((u === t) - 1 / T) * P[u][v] * ((v === t) - 1 / T);
    predC /= (T - 2 + T / T); }
  const years = [0, Math.floor(T / 2), T - 1];
  const A = {};               // per kind and year: sums for the cross-cohort covariance of cohorts 0 and 1
  for (const kd of ['mu', 'L', 'err']) A[kd] = years.map(() => ({ s0: 0, s1: 0, s00: 0, s11: 0, s01: 0 }));
  const meanCorrAcc = { s0: 0, s1: 0, s00: 0, s11: 0, s01: 0 };    // cohort means over years (cohort-level part)
  const Mx = [...Array(T)].map(() => new Array(T).fill(0)), m0 = new Array(T).fill(0), m1 = new Array(T).fill(0);
  let sumC = 0, sumC2 = 0, sumRho = 0, nRho = 0, nBad = 0, sumRawCorr = 0;
  const a = new Array(T).fill(1 / T), saa = 1 / T;
  for (let d = 0; d < N; d++) {
    const Cc = [];
    const base = []; for (let k = 1; k < T; k++) base.push(gauss());
    const Th = [];
    for (let j = 0; j < J; j++) { Th.push(th.map((v, k) => k === 0 ? v :
      v + Math.sqrt(tau2[k]) * (Math.sqrt(r) * base[k - 1] + Math.sqrt(1 - r) * gauss()))); }
    for (let j = 0; j < J; j++) { Cc.push([]); for (let t = 0; t < T; t++) {
      const row = []; let lc = 0;
      for (let k = 0; k < T; k++) { lc += Th[j][k] + Math.sqrt(sig2[k]) * gauss(); row.push(Math.exp(lc)); }
      Cc[j].push(row); } }
    const pHat = (cohorts) => {
      const f = new Array(T).fill(1);
      for (let k = 1; k < T; k++) { let nu = 0, de = 0;
        for (const j of cohorts) for (let t = 0; t < T; t++) if (age(t) > k) { nu += Cc[j][t][k]; de += Cc[j][t][k - 1]; }
        f[k] = nu / de; }
      return [...Array(T)].map((_, t) => { let q = 1; for (let k = age(t); k < T; k++) q /= f[k]; return q; });
    };
    const all = [...Array(J).keys()];
    const ph = pooled ? pHat(all) : null;
    const pj = all.map(j => pooled ? ph : pHat([j]));
    const mu = all.map(j => [...Array(T)].map((_, t) => Cc[j][t][age(t) - 1] / (w * pj[j][t])));
    const L = all.map(j => [...Array(T)].map((_, t) => Cc[j][t][T - 1] / w));
    const E = all.map(j => mu[j].map((v, t) => v - L[j][t]));
    const add = (acc, x, y) => { acc.s0 += x; acc.s1 += y; acc.s00 += x * x; acc.s11 += y * y; acc.s01 += x * y; };
    years.forEach((t, i) => { add(A.mu[i], mu[0][t], mu[1][t]); add(A.L[i], L[0][t], L[1][t]); add(A.err[i], E[0][t], E[1][t]); });
    for (let t = 0; t < T; t++) { m0[t] += mu[0][t]; m1[t] += mu[1][t]; for (let u = 0; u < T; u++) Mx[t][u] += mu[0][t] * mu[1][u]; }
    const mb = all.map(j => mu[j].reduce((x, v) => x + v, 0) / T);
    add(meanCorrAcc, mb[0], mb[1]);
    // fits on cohorts 0 and 1: residuals about the equal-weight mean
    const res = [0, 1].map(j => mu[j].map(v => v - mb[j]));
    let num = 0, sa = 0, sb = 0; for (let t = 0; t < T; t++) { num += res[0][t] * res[1][t]; sa += res[0][t] ** 2; sb += res[1][t] ** 2; }
    const dsum = T - 2 + T * saa;           // sum_t d_t with equal weights
    const Ch12 = num / dsum; sumC += Ch12; sumC2 += Ch12 * Ch12;
    sumRawCorr += num / Math.sqrt(sa * sb);
    // diagonals: E sum u_t r_t^2 = C sum u_t (1-2a_t+saa) + s2 sum_t u_t sum_s (delta_ts - a_s)^2 /(w p_s)
    const diag = (j) => {
      const row = (u) => { let cc = 0, nn = 0, rhs = 0;
        for (let t = 0; t < T; t++) { cc += u[t] * (1 - 2 * a[t] + saa);
          let q = 0; for (let s = 0; s < T; s++) q += ((s === t) - a[s]) ** 2 / (w * pj[j][s]);
          nn += u[t] * q; rhs += u[t] * res[j][t] ** 2; }
        return [cc, nn, rhs]; };
      const r1 = row(new Array(T).fill(1)), r2 = row(pj[j]);
      const det = r1[0] * r2[1] - r1[1] * r2[0];
      return (r1[2] * r2[1] - r1[1] * r2[2]) / det;
    };
    const c11 = diag(0), c22 = diag(1);
    if (c11 > 0 && c22 > 0) sumRho += Math.max(-1, Math.min(1, Ch12 / Math.sqrt(c11 * c22))); else { nBad++; }
    nRho++;
  }
  const cv = x => x.s01 / N - (x.s0 / N) * (x.s1 / N);
  const vr = (x, k) => (k ? x.s11 : x.s00) / N - ((k ? x.s1 : x.s0) / N) ** 2;
  const cr = x => cv(x) / Math.sqrt(vr(x, 0) * vr(x, 1));
  const mean = sumC / N, se = Math.sqrt((sumC2 / N - mean * mean) / N);
  const fmt = x => (x * 1e4).toFixed(2);
  console.log(`\n${name}: J = ${J}, T = ${T}, r = ${r}${kappa !== 1 ? ', kappa = ' + kappa + ' (no parameter variance)' : ''}, ${pooled ? 'pooled' : 'per-cohort'} pattern, tau_k^2 = S143 Gamma increment (J = 2 pooled)`);
  console.log('  cross-cohort cov x1e-4 (corr) simulated / first order, for accident years oldest | middle | newest');
  for (const [kd, lab, mode] of [['mu', 'CL loss ratio mu^   ', 'mu'], ['L', 'realised ultimate L  ', 'L'], ['err', 'prediction error mu^-L', 'err']]) {
    console.log(`   ${lab}: ` + years.map((t, i) =>
      `${fmt(cv(A[kd][i]))}(${cr(A[kd][i]).toFixed(2)})/${fmt(pred(t, t, mode))}`).join('   '));
  }
  { let dg = 0, off = 0, pdg = 0, poff = 0;     // mass of the full cross-cov matrix of mu^ over (t,u): diagonal / off-diagonal
    for (let t = 0; t < T; t++) for (let u = 0; u < T; u++) {
      const c = Mx[t][u] / N - (m0[t] / N) * (m1[u] / N), q = pred(t, u, 'mu');
      if (t === u) { dg += c; pdg += q; } else { off += c; poff += q; } }
    console.log(`  cross-cov matrix of mu^ over years, mean entry x1e-4: diagonal ${fmt(dg / T)} (first order ${fmt(pdg / T)}), off-diagonal ${fmt(off / (T * T - T))} (first order ${fmt(poff / (T * T - T))})`); }
  console.log(`  corr of cohort means (over years) across draws: ${cr(meanCorrAcc).toFixed(2)}   (the level part: flat in t)`);
  console.log(`  fits on mu^: E C^_12 = ${fmt(mean)} ± ${fmt(se)} e-4 (first order ${fmt(predC)});  mean rho^ = ${(sumRho / N).toFixed(3)} (rho^ undefined/clipped in ${(100 * nBad / N).toFixed(0)}% of draws);` +
    ` mean raw residual corr = ${(sumRawCorr / N).toFixed(3)}`);
}

const paid = [.08, .2, .32, .45, .58, .7, .8, .88, .95, 1];
const inc = [.3, .55, .7, .8, .87, .92, .95, .97, .99, 1];
const base = { J: 2, m: 0.7, w: 1000, s2: 1 };
console.log(`S150, ${N} draws; paid / incurred patterns of S143, m = 0.7, w = 1000, s2 = 1`);
for (const [pn, Y] of [['paid', paid], ['incurred', inc]])
  for (const [r, pooled] of [[0, false], [0, true], [0.5, false], [0.5, true], [1, false], [1, true]])
    run({ ...base, name: pn, Y, r, pooled });
for (const [r, pooled] of [[0, true], [1, false], [1, true]])
  run({ ...base, name: 'paid', Y: paid, J: 4, r, pooled });
// control: T = 0 (lognormal noise, fixed pattern), pooled: Finding 91 / S143 in the multiplicative world
run({ ...base, name: 'paid', Y: paid, r: 0, pooled: true, kappa: 0 });
run({ ...base, name: 'incurred', Y: inc, r: 0, pooled: true, kappa: 0 });
