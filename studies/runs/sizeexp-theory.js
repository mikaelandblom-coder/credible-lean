// S189: the price of a wrong noise exponent, by company size (notes/size-exponent.md). Synthetic worlds, Buhlmann-Straub with size-dependent noise.
// Company j has size w_j (constant over its n years), level mu_j (variance tau2), noise variance nu(w_j) per year. A rule with exponent k uses weights w^k,
// fitted nu-tilde, tau2-tilde (the Buhlmann-Straub estimators) and z_j = tau2~ / (tau2~ + nu~ / (n w_j^k)).
// Part 1 (exact, known collective mean, the fitted nu~, tau2~ replaced by their expectations): per-company excess over the best rule,
//   exact (tau2 + N_j)(z_j - z*_j)^2 against the second-order form tau2 z*(1 - z*)^2 (log k~_j - log k_j)^2, k = N / tau2 the noise-to-signal ratio.
// Part 2 (Monte Carlo, everything fitted from the data, kappa-hat as in S184/S185 by quasi-Poisson regression of squared deviations on log size):
//   held-out style score (target mu_j) of R2 (fitted exponent) against R1 (w), per size tercile, per company and size-weighted; Var(kappa-hat) against
//   the approximation (2 + g2) / (J (n - 1) s_l^2), g2 = excess kurtosis of the noise, s_l^2 = variance of log size over companies.
// Worlds: A pure power law nu0 w^-0.4; B curved: exponent 0.34 below the median size, 1 above (S187's two-class rule as truth); C, D pure power law 0.9, 0.97.
// World E (the model S188 found in the CAS data): premiums vary over a company's years (log sd 0.4 around its size c_j), Var X_js = sigma_j^2 / w_js with
//   sigma_j^2 = nu0 (c_j / c*)^(1 - 0.4): noise falls like 1/w within a company, like c^-0.4 between companies. Rules there: R1 (w), R2 (w^k, one fitted
//   exponent, as S185), R6 (w within, kB fitted between: weights c_j^(kB - 1) w_js, as S188). Part 3 checks the exact three-term split
//   MSE_j = MSE*_j + (tau2 + N*_j)(z - z*_j)^2 + z^2 (N^v_j - N*_j) against Monte Carlo for a fixed rule (weights w^0.4, z = 0.5, known mean).
// Run: node studies/runs/sizeexp-theory.js [R] (default 2000; output sizeexp-theory.out.txt).
'use strict';
const E = require('../../app/engine.js');
const fs = require('fs'), path = require('path');
const sum = (x) => x.reduce((a, b) => a + b, 0);
const out = []; const P = (s = '') => { out.push(s); console.log(s); };
const R = +process.argv[2] || 2000;
function mulberry32(a) { return () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
const rnd = mulberry32(20261222);
const gauss = () => { let u = 0; while (u === 0) u = rnd(); return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * rnd()); };
const gamma2 = () => { // standardized gamma(shape 2): mean 0, variance 1, excess kurtosis 3
  let g = 0; for (let i = 0; i < 2; i++) { let u = 0; while (u === 0) u = rnd(); g -= Math.log(u); } return (g - 2) / Math.SQRT2; };
const qnorm = (p) => { // Acklam
  const a = [-39.6968302866538, 220.946098424521, -275.928510446969, 138.357751867269, -30.6647980661472, 2.50662827745924], b = [-54.4760987982241, 161.585836858041, -155.698979859887, 66.8013118877197, -13.2806815528857], c = [-0.00778489400243029, -0.322396458041136, -2.40075827716184, -2.54973253934373, 4.37466414146497, 2.93816398269878], d = [0.00778469570904146, 0.32246712907004, 2.445134137143, 3.75440866190742];
  if (p < 0.02425) { const q = Math.sqrt(-2 * Math.log(p)); return (((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5]) / ((((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q + 1); }
  if (p > 1 - 0.02425) return -qnorm(1 - p);
  const q = p - 0.5, r = q * q; return (((((a[0] * r + a[1]) * r + a[2]) * r + a[3]) * r + a[4]) * r + a[5]) * q / (((((b[0] * r + b[1]) * r + b[2]) * r + b[3]) * r + b[4]) * r + 1); };
const J = 75, n = 5, TAU2 = 0.01, CMED = 5, SL = 1.6, K0 = 0.6; // k = N / tau2 = 0.6 at the median size (CAS tercile 2, S185)
const w = Array.from({ length: J }, (_, j) => CMED * Math.exp(SL * qnorm((j + 0.5) / J)));
const NU0 = K0 * n * TAU2; // nu(CMED)
const WORLDS = {
  A: { name: 'A pure power law, exponent 0.4', nu: (x) => NU0 * Math.pow(x / CMED, -0.4) },
  B: { name: 'B curved: exponent 0.34 below the median size, 1 above', nu: (x) => NU0 * Math.pow(x / CMED, x <= CMED ? -0.34 : -1) },
  C: { name: 'C pure power law, exponent 0.9', nu: (x) => NU0 * Math.pow(x / CMED, -0.9) },
  D: { name: 'D pure power law, exponent 0.97', nu: (x) => NU0 * Math.pow(x / CMED, -0.97) },
  E: { name: 'E company dispersion: 1/w within a company, c^-0.4 between companies; premiums vary over years (log sd 0.4)', E: true, nu: (x) => NU0 * Math.pow(x / CMED, -0.4) },
};
const SW = 0.4, Wy = w.map((c, j) => Array.from({ length: n }, (_, t) => c * Math.exp(SW * qnorm((((j + 3 * t) % n) + 0.5) / n) - SW * SW / 2)));
// world E noise variance of cell (j, t): sigma_j^2 / (w_jt / c_j), sigma_j^2 = nu(c_j); other worlds: nu(w_j) (premium constant over years)
const cellVar = (Wd, j, t) => (Wd.E ? Wd.nu(w[j]) * w[j] / Wy[j][t] : Wd.nu(w[j]));
const prem = (Wd) => (Wd.E ? Wy : w.map((c) => Array(n).fill(c)));
const terc = [0, 1, 2].map((g) => [...Array(J).keys()].slice(Math.floor(g * J / 3), Math.floor((g + 1) * J / 3)));
const ls = w.map(Math.log), lbar = sum(ls) / J, sl2 = sum(ls.map((l) => (l - lbar) ** 2)) / J;

// Part 1: the expected Buhlmann-Straub fit of a rule with exponent k in world nu, and its exact and second-order excess per company
function popRule(nu, k) {
  const v = w.map((x) => Math.pow(x, k)), wt = v.map((x) => n * x), W = sum(wt);
  const s2 = sum(w.map((x, j) => (n - 1) * v[j] * nu(x))) / (J * (n - 1));
  const V = w.map((x) => TAU2 + nu(x) / n);
  const t2 = (sum(wt.map((a, j) => a * (1 - a / W) * V[j])) - (J - 1) * s2) / (W - sum(wt.map((a) => a * a)) / W);
  return w.map((x, j) => { const N = nu(x) / n, zs = TAU2 / (TAU2 + N), Nt = s2 / wt[j], z = t2 / (t2 + Nt), k1 = N / TAU2, kt = Nt / t2;
    return { exact: (TAU2 + N) * (z - zs) ** 2, approx: TAU2 * zs * (1 - zs) ** 2 * Math.log(kt / k1) ** 2, best: TAU2 * N / (TAU2 + N), z, zs }; });
}
// Part 2 helpers
function slopeQP(sz, y) { let b0 = Math.log(sum(y) / y.length), b1 = 0;
  for (let it = 0; it < 50; it++) { let g0 = 0, g1 = 0, h00 = 0, h01 = 0, h11 = 0;
    for (let i = 0; i < y.length; i++) { const x = Math.log(sz[i]), mu = Math.exp(b0 + b1 * x), r = y[i] - mu; g0 += r; g1 += r * x; h00 += mu; h01 += mu * x; h11 += mu * x * x; }
    const det = h00 * h11 - h01 * h01, d0 = (h11 * g0 - h01 * g1) / det, d1 = (-h01 * g0 + h00 * g1) / det; b0 += d0; b1 += d1; if (Math.abs(d0) + Math.abs(d1) < 1e-12) break; }
  return b1; }
// fitted exponent as S184/S185: weights v = c^kB (w/c)^kW; squared deviations from the v-weighted company mean, scaled by v / (1 - a), quasi-Poisson on
// log size; one = true: one exponent on the cell's premium (R2); one = false: kW = 1 fixed, slope on log c_j only (R6)
function fitKappa(X, Wm, one) {
  let k = 1; for (let it = 0; it < 100; it++) { const y = [], sz = [];
    X.forEach((r, j) => { const v = Wm[j].map((x) => (one ? Math.pow(x, k) : Math.pow(w[j], k) * x / w[j])), V = sum(v), m = sum(r.map((x, t) => v[t] * x)) / V;
      r.forEach((x, t) => { y.push(v[t] * (x - m) ** 2 / (1 - v[t] / V)); sz.push(one ? Wm[j][t] : w[j]); }); });
    const kn = k - slopeQP(sz, y); if (Math.abs(kn - k) < 1e-9) { k = kn; break; } k = kn; }
  return k; }
const predictV = (X, V) => { const f = E.fitBS({ X, w: V }); return f.means.map((m, j) => f.z[j] * m + (1 - f.z[j]) * f.mu); };
const predict = (X, k, Wm) => predictV(X, Wm.map((r) => r.map((x) => Math.pow(x, k))));
const pct = (a, p) => { const x = [...a].sort((u, v) => u - v); return x[Math.min(x.length - 1, Math.floor(p * x.length))]; };

P(`S189: price of a wrong noise exponent by size. J = ${J} companies, n = ${n} years, tau2 = ${TAU2}, sizes lognormal quantiles (median ${CMED}, sd of log ${SL}), k = N/tau2 = ${K0} at the median.`);
for (const [key, Wd] of Object.entries(WORLDS)) {
  P(`\n==== World ${Wd.name} ====`);
  P('k = N/tau2 by tercile: ' + terc.map((ii) => (sum(ii.map((j) => Wd.nu(w[j]) / n / TAU2)) / ii.length).toFixed(2)).join(' / ') + ';  best z: ' + terc.map((ii) => (sum(ii.map((j) => TAU2 / (TAU2 + Wd.nu(w[j]) / n))) / ii.length).toFixed(2)).join(' / '));
  // Part 2 first, to get the mean fitted exponent
  const res = {};
  for (const [law, draw, g2] of [['normal', gauss, 0], ['gamma(2)', gamma2, 3]]) {
    const ks = [], kbs = [], e1 = Array(J).fill(0), e2 = Array(J).fill(0), e6 = Array(J).fill(0), Wm = prem(Wd);
    for (let r = 0; r < R; r++) {
      const mu = w.map(() => Math.sqrt(TAU2) * gauss()), X = w.map((x, j) => Array.from({ length: n }, (_, t) => mu[j] + Math.sqrt(cellVar(Wd, j, t)) * draw()));
      const kh = fitKappa(X, Wm, true); ks.push(kh);
      const m1 = predict(X, 1, Wm), m2 = predict(X, kh, Wm);
      let m6 = null; if (Wd.E) { const kb = fitKappa(X, Wm, false); kbs.push(kb); m6 = predictV(X, Wm.map((rw, j) => rw.map((x) => Math.pow(w[j], kb - 1) * x))); }
      for (let j = 0; j < J; j++) { e1[j] += (m1[j] - mu[j]) ** 2 / R; e2[j] += (m2[j] - mu[j]) ** 2 / R; if (m6) e6[j] += (m6[j] - mu[j]) ** 2 / R; }
    }
    const mk = sum(ks) / R, vk = sum(ks.map((x) => (x - mk) ** 2)) / (R - 1), vapprox = (2 + g2) / (J * (n - 1) * sl2);
    res[law] = { mk, vk };
    P(`  fitted (${law} noise, R = ${R}): kappa-hat mean ${mk.toFixed(3)}, sd ${Math.sqrt(vk).toFixed(3)} (approximation sqrt((2+g2)/(J(n-1)s_l^2)) = ${Math.sqrt(vapprox).toFixed(3)})`);
    const dpc = (a, b) => (100 * (a / b - 1)).toFixed(1) + ' %';
    P('    R2 (fitted exponent) vs R1 (w) MSE of the level: terciles small / mid / large ' + terc.map((ii) => dpc(sum(ii.map((j) => e2[j])), sum(ii.map((j) => e1[j])))).join(' / ')
      + `;  per company ${dpc(sum(e2), sum(e1))};  size-weighted ${dpc(sum(e2.map((e, j) => e * w[j])), sum(e1.map((e, j) => e * w[j])))}`);
    if (Wd.E) P(`    R6 (w within, kB fitted: mean ${(sum(kbs) / R).toFixed(3)}, sd ${Math.sqrt(sum(kbs.map((x) => (x - sum(kbs) / R) ** 2)) / (R - 1)).toFixed(3)}) vs R1: terciles ` + terc.map((ii) => dpc(sum(ii.map((j) => e6[j])), sum(ii.map((j) => e1[j])))).join(' / ')
      + `;  per company ${dpc(sum(e6), sum(e1))};  size-weighted ${dpc(sum(e6.map((e, j) => e * w[j])), sum(e1.map((e, j) => e * w[j])))}`);
  }
  // Part 1: exact excess, known moments, at exponent 1 and at the mean fitted exponent (premium constant over years)
  if (!Wd.E) for (const k of [1, res.normal.mk]) {
    const pr = popRule(Wd.nu, k);
    const rel = (ii) => 100 * sum(ii.map((j) => pr[j].exact)) / sum(ii.map((j) => pr[j].best));
    const maxRelErr = Math.max(...pr.filter((q) => q.exact > 1e-12 * TAU2).map((q) => Math.abs(q.approx / q.exact - 1)));
    P(`  exact (expected fit, known mean), exponent ${k.toFixed(3)}: excess over the best rule, % of its MSE, terciles ${terc.map((ii) => rel(ii).toFixed(1)).join(' / ')} %;  per company ${(100 * sum(pr.map((q) => q.exact)) / sum(pr.map((q) => q.best))).toFixed(1)} %, size-weighted ${(100 * sum(pr.map((q, j) => q.exact * w[j])) / sum(pr.map((q, j) => q.best * w[j]))).toFixed(1)} %;  second-order form: worst relative error ${(100 * maxRelErr).toFixed(0)} %`);
  }
}
// second-order accuracy for small misspecification, world A
{ const pr = popRule(WORLDS.A.nu, 0.5), r = pr.filter((q) => q.exact > 1e-14).map((q) => q.approx / q.exact);
  P(`\nsecond-order form, world A with exponent 0.5 (truth 0.4): approx/exact over companies ${Math.min(...r).toFixed(3)}..${Math.max(...r).toFixed(3)}`); }
// Part 3: the three-term split in world E, a fixed rule (weights w^0.4 within, z = 0.5, known collective mean 0), Monte Carlo against the formula
{ const Wd = WORLDS.E, Z = 0.5, RR = 20 * R, mc = Array(J).fill(0); let worst = 0;
  const v = Wy.map((r) => r.map((x) => Math.pow(x, 0.4))), sig = w.map((c) => Wd.nu(c) * c); // Var X_jt = sig_j / w_jt
  for (let r = 0; r < RR; r++) for (let j = 0; j < J; j++) { const mu = Math.sqrt(TAU2) * gauss(); let a = 0; for (let t = 0; t < n; t++) a += v[j][t] * (mu + Math.sqrt(sig[j] / Wy[j][t]) * gauss()); const xb = a / sum(v[j]); mc[j] += (Z * xb - mu) ** 2 / RR; }
  const terms = w.map((_, j) => { const Ws = sum(Wy[j]), Ns = sig[j] / Ws, Nv = sig[j] * sum(v[j].map((x, t) => x * x / Wy[j][t])) / sum(v[j]) ** 2, zs = TAU2 / (TAU2 + Ns);
    return { best: TAU2 * Ns / (TAU2 + Ns), zpart: (TAU2 + Ns) * (Z - zs) ** 2, wpart: Z * Z * (Nv - Ns) }; });
  for (let j = 0; j < J; j++) { const f = terms[j].best + terms[j].zpart + terms[j].wpart; worst = Math.max(worst, Math.abs(mc[j] / f - 1)); }
  P(`\nPart 3, world E, fixed rule (w^0.4 within, z = 0.5, known mean): Monte Carlo (${RR} draws per company) against MSE* + (tau2 + N*)(z - z*)^2 + z^2 (N^v - N*): worst relative gap over ${J} companies ${(100 * worst).toFixed(2)} %`); }
fs.writeFileSync(path.join(__dirname, 'sizeexp-theory.out.txt'), out.join('\n') + '\n');
