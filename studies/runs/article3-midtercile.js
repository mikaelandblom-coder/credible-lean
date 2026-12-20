// S190: why does R6 (year weights w p, company size only in z) lose +10 % against R1 (w p) in the middle size tercile of the
// 1988-90 -> 1991-97 split of S188 (article 3, Section 5, company-size paragraph; Gemini review 2026-12-20, section B)?
// (1) which companies carry the excess (per-company contributions, leave-one-out);
// (2) which held-out years: per held-out accident year, the slope of the held-out deviation on the training deviation
//     (an estimate of the vertex rho z* of the drift version of Proposition 5.5) against the factors z of R1 and R6;
// (3) is +10 % sampling noise? Parametric bootstrap under the fitted R6 model (no drift; R6 is then the right rule up to fitting
//     noise): simulate training and held-out cells with the data's premiums and development, refit R1 and R6 (kB too), score;
//     normal and standardised gamma(2) noise; also with a level drift rho between training and held-out years.
// Run: node studies/runs/article3-midtercile.js [B] (default 2000; output article3-midtercile.out.txt). Machinery copied from
// article3-sizecurve.js (S188).
'use strict';
const out = []; const P = (s = '') => { out.push(s); console.log(s); };
const B = +process.argv[2] || 2000;
const SPLITS = [3, 5, 7];
const E = require('../../app/engine.js');
const fs = require('fs'), path = require('path');
const sum = (x) => x.reduce((a, b) => a + b, 0);
const dot = (x, y) => x.reduce((s, v, i) => s + v * y[i], 0);
const mv = (K, x) => K.map((r) => r.reduce((s, v, j) => s + v * x[j], 0));
let NTR = 5; // training years s = 0..NTR-1, set per split
const rowsAll = fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('GR')).map((l) => l.split(',').map(Number));
const cos = [...new Set(rowsAll.map((r) => r[0]))], cidx = new Map(cos.map((g, j) => [g, j])), JJ = cos.length, TT = 10, T0 = 1988, FLOOR = 0.1, COL = 5;
const Xl = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0))), Wl = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0)));
for (const r of rowsAll) { const [g, ay, lag, pr] = r, inc = r[COL]; if (pr / 1000 >= FLOOR && inc >= 0) { const j = cidx.get(g); Wl[lag][j][ay - T0] = pr / 1000; Xl[lag][j][ay - T0] = inc / pr; } }
const lagOf = (s) => TT - s;
function linkF(list) {
  const fl = Array(TT + 1).fill(1), F = Array(TT + 2).fill(1);
  for (let b = 1; b <= 9; b++) { let n = 0, d = 0;
    for (const j of list) for (let s = 0; s <= TT - 1 - b; s++) if (Wl[b][j][s] > 0 && Wl[b + 1][j][s] > 0) { n += Wl[b][j][s] * Xl[b + 1][j][s]; d += Wl[b][j][s] * Xl[b][j][s]; }
    fl[b] = n / d; }
  for (let a = 9; a >= 1; a--) F[a] = F[a + 1] * fl[a];
  return F;
}
const eligible = (j) => [...Array(NTR).keys()].filter((s) => Wl[lagOf(s)][j][s] > 0).length >= 3;
const meanPrem = (j) => { const v = []; for (let s = 0; s < TT; s++) if (Wl[lagOf(s)][j][s] > 0) v.push(Wl[lagOf(s)][j][s]); return sum(v) / v.length; };
const F0 = linkF([...Array(JJ).keys()]); let ids0 = [];

// data of a list of companies (repeats allowed) under link ratios F
function dataOf(list, F) {
  const pa = (a) => 1 / F[a], p = (s) => pa(lagOf(s));
  const has = (j, s) => Wl[lagOf(s)][j][s] > 0;
  const U = (j, s) => (has(j, s) ? Xl[lagOf(s)][j][s] * F[lagOf(s)] : 0);
  const w = (j, s) => Wl[lagOf(s)][j][s];
  const S = [...Array(TT).keys()];
  return { list, F, p, has, U, w, X: list.map((j) => S.map((s) => U(j, s))), Wm: list.map((j) => S.map((s) => w(j, s))), S };
}
// quasi-Poisson regression of y on [1, log size], log link; returns slope
function slopeQP(sz, y) {
  let b0 = Math.log(sum(y) / y.length), b1 = 0;
  for (let it = 0; it < 50; it++) {
    let g0 = 0, g1 = 0, h00 = 0, h01 = 0, h11 = 0;
    for (let i = 0; i < y.length; i++) { const x = Math.log(sz[i]), mu = Math.exp(b0 + b1 * x); const r = y[i] - mu; g0 += r; g1 += r * x; h00 += mu; h01 += mu * x; h11 += mu * x * x; }
    const det = h00 * h11 - h01 * h01, d0 = (h11 * g0 - h01 * g1) / det, d1 = (-h01 * g0 + h00 * g1) / det;
    b0 += d0; b1 += d1; if (Math.abs(d0) + Math.abs(d1) < 1e-12) break;
  }
  return b1;
}
// rows used: scaled deviations at trial exponent kp; sizeFn(i, s) = the size variable
function rowsAt(D, kp, sizeFn) {
  const v = D.Wm.map((r, i) => r.map((w, s) => (w > 0 ? Math.pow(w, kp) * D.p(s) : 0)));
  const d = { X: D.X, w: v }, m = E.cohortMeans(d).m, vstar = v.map(sum), y = [], sz = [];
  D.list.forEach((j, i) => { for (const s of D.S) if (v[i][s] > 0) { const a = v[i][s] / vstar[i]; if (a >= 0.9) continue;
    y.push(v[i][s] * (D.X[i][s] - m[i]) ** 2 / (1 - a)); sz.push(sizeFn(i, s)); } });
  return { y, sz };
}
function fitKappa(D, sizeFn) {
  let k = 1;
  for (let it = 0; it < 100; it++) {
    const { y, sz } = rowsAt(D, k, sizeFn), b1 = slopeQP(sz, y), kn = k - b1;
    if (Math.abs(kn - k) < 1e-9) { k = kn; break; } k = kn;
  }
  return k;
}
function fitAt(D, k) { // nu0, tau2 from fitBS with precision w^k p
  const d = { X: D.X, w: D.Wm.map((r) => r.map((w, s) => (w > 0 ? Math.pow(w, k) * D.p(s) : 0))) };
  const f = E.fitBS(d); return { nu0: f.sigma2, t2: f.tau2 };
}
const cellSize = (D) => (i, s) => D.Wm[i][s];
const coSize = (D) => (i) => meanPrem(D.list[i]);
// seeded generator
function mulberry32(a) { return () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
let rnd = mulberry32(20261221);
const pick = (arr) => Array.from({ length: arr.length }, () => arr[Math.floor(rnd() * arr.length)]);
const pct = (a, p) => { const x = [...a].filter(Number.isFinite).sort((u, v) => u - v); return x[Math.min(x.length - 1, Math.floor(p * x.length))]; };

function trainData(list, F) { const D = dataOf(list, F);
  D.Wm = D.Wm.map((r) => r.map((w, s) => (s < NTR ? w : 0))); D.X = D.X.map((r, i) => r.map((x, s) => (s < NTR ? x : 0))); return D; }
const compMean = (D) => D.Wm.map((r) => { const v = r.filter((w) => w > 0); return sum(v) / v.length; }); // training mean premium
// Gaussian REML for tau0 given lam; x = weighted company means, pi = total precision, nu = noise scale, c = size
function negll(x, pi, nu, c, tau0, lam) {
  const v = x.map((_, i) => tau0 * Math.pow(c[i], -lam) + nu / pi[i]), W = v.map((a) => 1 / a), sw = sum(W), mu = dot(W, x) / sw;
  return 0.5 * (sum(v.map(Math.log)) + sum(x.map((xi, i) => (xi - mu) ** 2 * W[i])) + Math.log(sw));
}
function fitTau(x, pi, nu, c, lam) { // golden section on log tau0
  let a = Math.log(1e-6), b = Math.log(5); const g = (Math.sqrt(5) - 1) / 2; let x1 = b - g * (b - a), x2 = a + g * (b - a), f1 = negll(x, pi, nu, c, Math.exp(x1), lam), f2 = negll(x, pi, nu, c, Math.exp(x2), lam);
  for (let it = 0; it < 80; it++) { if (f1 < f2) { b = x2; x2 = x1; f2 = f1; x1 = b - g * (b - a); f1 = negll(x, pi, nu, c, Math.exp(x1), lam); } else { a = x1; x1 = x2; f1 = f2; x2 = a + g * (b - a); f2 = negll(x, pi, nu, c, Math.exp(x2), lam); } }
  const t = Math.exp((a + b) / 2); return { tau0: t, nll: negll(x, pi, nu, c, t, lam) };
}
function fitLam(x, pi, nu, c) { let best = null; for (let l = -1.5; l <= 1.5001; l += 0.05) { const f = fitTau(x, pi, nu, c, l); if (!best || f.nll < best.nll) best = { lam: l, ...f }; } return best; }
function qpN(Xd, y) { // quasi-Poisson, log link, design rows Xd (with intercept); returns coefficients
  const q = Xd[0].length; let b = Array(q).fill(0); b[0] = Math.log(sum(y) / y.length);
  for (let it = 0; it < 60; it++) { const g = Array(q).fill(0), H = Array.from({ length: q }, () => Array(q).fill(0));
    for (let i = 0; i < y.length; i++) { const mu = Math.exp(dot(b, Xd[i])), r = y[i] - mu; for (let a = 0; a < q; a++) { g[a] += r * Xd[i][a]; for (let c = 0; c < q; c++) H[a][c] += mu * Xd[i][a] * Xd[i][c]; } }
    const A = H.map((row, a) => [...row, g[a]]); for (let c = 0; c < q; c++) { let pv = c; for (let r = c + 1; r < q; r++) if (Math.abs(A[r][c]) > Math.abs(A[pv][c])) pv = r; [A[c], A[pv]] = [A[pv], A[c]];
      for (let r = 0; r < q; r++) if (r !== c) { const f = A[r][c] / A[c][c]; for (let k = c; k <= q; k++) A[r][k] -= f * A[c][k]; } }
    const d = A.map((row, a) => row[q] / row[a]); b = b.map((x, a) => x + d[a]); if (sum(d.map(Math.abs)) < 1e-12) break; }
  return b; }
// precision weights of the two-exponent model; kW = null fixes kW = 1
const prec2 = (D, cm, kB, kW) => D.Wm.map((r, i) => r.map((x, s) => (x > 0 ? Math.pow(cm[i], kB) * Math.pow(x / cm[i], kW) * D.p(s) : 0)));
function fitTwo(D, fixW) { const cm = compMean(D); let kB = 1, kW = 1;
  for (let it = 0; it < 200; it++) { const v = prec2(D, cm, kB, kW), m = E.cohortMeans({ X: D.X, w: v }).m, vs = v.map(sum), y = [], Xd = [];
    D.list.forEach((_, i) => { for (const s of D.S) if (v[i][s] > 0) { const a = v[i][s] / vs[i]; if (a >= 0.9) continue; y.push(v[i][s] * (D.X[i][s] - m[i]) ** 2 / (1 - a));
      Xd.push(fixW ? [1, Math.log(cm[i])] : [1, Math.log(cm[i]), Math.log(D.Wm[i][s] / cm[i])]); } });
    const b = qpN(Xd, y), nB = kB - b[1], nW = fixW ? 1 : kW - b[2]; const done = Math.abs(nB - kB) + Math.abs(nW - kW) < 1e-9; kB = nB; kW = nW; if (done) break; }
  return { kB, kW, cm }; }
const dp = (a, b) => 100 * (a / b - 1);
const rule = (D, k) => { const w = D.Wm.map((r) => r.map((x, s) => (x > 0 ? Math.pow(x, k) * D.p(s) : 0))), bs = E.fitBS({ X: D.X, w }), pi = w.map(sum), xb = D.X.map((r, i) => sum(r.map((x, s) => x * w[i][s])) / pi[i]);
  const z = pi.map((p) => bs.tau2 / (bs.tau2 + bs.sigma2 / p)), mu = dot(z, xb) / sum(z); return { z, xb, mu, m: xb.map((x, i) => z[i] * x + (1 - z[i]) * mu), nu: bs.sigma2, t2: bs.tau2 }; };
const rule6 = (Dx, f) => { const w = prec2(Dx, f.cm, f.kB, 1), bs = E.fitBS({ X: Dx.X, w }), pi = w.map(sum), xb = Dx.X.map((r, i) => sum(r.map((x, s) => x * w[i][s])) / pi[i]);
  const z = pi.map((q) => bs.tau2 / (bs.tau2 + bs.sigma2 / q)), mu = dot(z, xb) / sum(z); return { z, xb, mu, m: xb.map((x, i) => z[i] * x + (1 - z[i]) * mu), nu: bs.sigma2, t2: bs.tau2, pi }; };
const terc = (cm, ok) => { const idx = cm.map((_, i) => i).filter(ok).sort((a, b) => cm[a] - cm[b]), n = idx.length; return [0, 1, 2].map((g) => idx.slice(Math.floor(g * n / 3), Math.floor((g + 1) * n / 3))); };
const mse = (R, T, ii) => sum(ii.map((i) => (T[i] - R.m[i]) ** 2)) / ii.length;
const randn = () => { let u = 0, v = 0; while (u === 0) u = rnd(); while (v === 0) v = rnd(); return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * v); };
const gamma2 = () => { let g = 0; for (let k = 0; k < 2; k++) { let u = 0; while (u === 0) u = rnd(); g -= Math.log(u); } return (g - 2) / Math.SQRT2; };
const f1 = (x, d = 1) => x.toFixed(d), f3 = (x) => x.toFixed(3);

const summary = [];
for (const n of SPLITS) {
  NTR = n; const ids = [...Array(JJ).keys()].filter(eligible);
  const TR = `${T0}-${String(T0 + NTR - 1).slice(2)}`, TE = `${T0 + NTR}-${String(T0 + TT - 1).slice(2)}`;
  const D = trainData(ids, F0), Df = dataOf(ids, F0), fit = fitTwo(D, true), R1 = rule(D, 1), R6 = rule6(D, fit), cm = fit.cm;
  // held-out target per company (premium-weighted CL ultimate ratio over the held-out years) and per held-out year
  const Tyr = ids.map((j) => { const r = []; for (let s = NTR; s < TT; s++) r.push(Df.has(j, s) ? Df.U(j, s) : NaN); return r; });
  const Wyr = ids.map((j) => { const r = []; for (let s = NTR; s < TT; s++) r.push(Df.has(j, s) ? Df.w(j, s) : 0); return r; });
  const T = Tyr.map((r, i) => { const w = Wyr[i], b = sum(w); return b > 0 ? sum(r.map((x, k) => (w[k] > 0 ? x * w[k] : 0))) / b : NaN; });
  const ok = (i) => Number.isFinite(T[i]), tt = terc(cm, ok), allI = ids.map((_, i) => i).filter(ok);
  const scale = (R, ii) => { let a = 0, b = 0; for (const i of ii) { const d = R.z[i] * (R.xb[i] - R.mu); a += d * (T[i] - R.mu); b += d * d; } return a / b; };
  const rhoHat = Math.min(1, Math.max(0, scale(R6, allI)));
  P(`\n######## split ${TR} -> ${TE}: ${ids.length} companies; kB = ${f3(fit.kB)}; R1 nu ${R1.nu.toExponential(2)} tau2 ${R1.t2.toExponential(2)}; R6 nu ${R6.nu.toExponential(2)} tau2 ${R6.t2.toExponential(2)}`);
  P(`held-out scale of R6's z over all companies (empirical rho if R6's z is right): ${f3(scale(R6, allI))};  by tercile ${tt.map((ii) => f3(scale(R6, ii))).join(' / ')}`);
  P('per tercile: mean z of R1 / R6; slope b of held-out deviation (T - mu) on training deviation (xbar - mu), pooled held-out years (the empirical vertex rho z*, 1 = no drift and z* = 1);');
  P('  MSE R6 vs R1; the excess decomposed per company: largest contributions, share of the excess from the largest one, R6 vs R1 with that company left out');
  tt.forEach((ii, g) => {
    const mz = (R) => sum(ii.map((i) => R.z[i])) / ii.length;
    const sl = (Tv) => { let a = 0, b = 0; for (const i of ii) if (Number.isFinite(Tv[i])) { const d = R1.xb[i] - R1.mu; a += d * (Tv[i] - R1.mu); b += d * d; } return a / b; };
    const m1 = mse(R1, T, ii), m6 = mse(R6, T, ii), ex = ii.map((i) => ({ i, d: (T[i] - R6.m[i]) ** 2 - (T[i] - R1.m[i]) ** 2 })).sort((a, b) => b.d - a.d);
    const tot = sum(ex.map((e) => e.d)), top = ex[0], loo = ii.filter((i) => i !== top.i), loo2 = ii.filter((i) => i !== ex[0].i && i !== ex[1].i);
    P(`  tercile ${g + 1} (n ${ii.length}): z R1 ${f3(mz(R1))}, R6 ${f3(mz(R6))};  slope b ${f3(sl(T))};  MSE R6 vs R1 ${f1(dp(m6, m1))} %;  excess ${(tot / ii.length).toExponential(2)} (R1 MSE ${m1.toExponential(2)});  largest share ${f1(100 * top.d / tot, 0)} %, without it ${f1(dp(mse(R6, T, loo), mse(R1, T, loo)))} %, without the two largest ${f1(dp(mse(R6, T, loo2), mse(R1, T, loo2)))} %;  companies with R6 worse ${ex.filter((e) => e.d > 0).length} of ${ii.length}`);
    if (g === 1) {
      P('    middle tercile, companies by contribution (GRCODE, training mean premium $M, z R1, z R6, training dev, held-out dev, contribution / tercile excess):');
      for (const e of ex.slice(0, 6).concat(ex.slice(-3))) { const i = e.i; P(`      ${cos[ids[i]]}: c ${f1(cm[i], 2)}, z ${f3(R1.z[i])} / ${f3(R6.z[i])}, train ${f3(R1.xb[i] - R1.mu)}, held-out ${f3(T[i] - R1.mu)}, share ${f1(100 * e.d / tot, 0)} %`); }
      P('    per held-out year: slope b of that year\'s deviation on the training deviation, and R6 vs R1 scored on that year alone');
      for (let k = 0; k < TT - NTR; k++) { const Tk = Tyr.map((r) => r[k]), jj = ii.filter((i) => Number.isFinite(Tk[i]));
        P(`      ${T0 + NTR + k}: n ${jj.length}, slope ${f3(sl(Tk))}, R6 vs R1 ${f1(dp(mse(R6, Tk, jj), mse(R1, Tk, jj)))} %`); }
    }
  });
  // the other terciles per held-out year, slopes only
  P('  slope b per held-out year, terciles 1 / 2 / 3: ' + [...Array(TT - NTR).keys()].map((k) => `${T0 + NTR + k} ` + tt.map((ii) => { const Tk = Tyr.map((r) => r[k]); let a = 0, b = 0; for (const i of ii) if (Number.isFinite(Tk[i])) { const d = R1.xb[i] - R1.mu; a += d * (Tk[i] - R1.mu); b += d * d; } return f3(a / b); }).join('/')).join(';  '));

  // (3) parametric bootstrap under the fitted R6 model, optionally with level drift rho between training and held-out years
  const sdOf = (i, s) => Math.sqrt(R6.nu / (Math.pow(cm[i], fit.kB - 1) * Df.Wm[i][s] * Df.p(s)));
  const simulate = (noise, rho) => {
    const Ds = trainData(ids, F0), Ts = [];
    ids.forEach((j, i) => { const mu = R6.mu + Math.sqrt(R6.t2) * randn(), mu2 = R6.mu + rho * (mu - R6.mu) + Math.sqrt((1 - rho * rho) * R6.t2) * randn();
      let a = 0, b = 0;
      for (let s = 0; s < TT; s++) if (Df.Wm[i][s] > 0) { const x = (s < NTR ? mu : mu2) + sdOf(i, s) * noise();
        if (s < NTR) Ds.X[i][s] = x; else { a += Df.Wm[i][s] * x; b += Df.Wm[i][s]; } }
      Ts.push(b > 0 ? a / b : NaN); });
    const f = fitTwo(Ds, true), r1 = rule(Ds, 1), r6 = rule6(Ds, f), t3 = terc(cm, (i) => Number.isFinite(Ts[i]));
    const slp = (ii) => { let a = 0, b = 0; for (const i of ii) { const d = r1.xb[i] - r1.mu; a += d * (Ts[i] - r1.mu); b += d * d; } return a / b; };
    const r = t3.map((ii) => dp(mse(r6, Ts, ii), mse(r1, Ts, ii))); r.slope = slp(t3[1]); return r;
  };
  const obs = tt.map((ii) => dp(mse(R6, T, ii), mse(R1, T, ii)));
  const obsSlope = (() => { let a = 0, b = 0; for (const i of tt[1]) { const d = R1.xb[i] - R1.mu; a += d * (T[i] - R1.mu); b += d * d; } return a / b; })();
  for (const [lab, noise, rho] of [['normal, no drift', randn, 1], ['gamma(2), no drift', gamma2, 1], ['normal, drift rho 0.7', randn, 0.7], [`normal, drift rho = empirical ${f3(rhoHat)}`, randn, rhoHat]]) {
    rnd = mulberry32(20261230 + n); const res = []; for (let b = 0; b < B; b++) res.push(simulate(noise, rho));
    const col = (g) => res.map((r) => r[g]), q = (x) => `median ${f1(pct(x, 0.5))} [${f1(pct(x, 0.05))}, ${f1(pct(x, 0.95))}]`;
    const ge = (g) => 100 * res.filter((r) => r[g] >= obs[g]).length / B, anyGe10 = 100 * res.filter((r) => Math.max(...r) >= 10).length / B;
    const sl = res.map((r) => r.slope), slLe = 100 * sl.filter((x) => x <= obsSlope).length / B;
    P(`  simulated under fitted R6 (${lab}, B = ${B}): R6 vs R1 by tercile ${[0, 1, 2].map((g) => q(col(g)) + ` (>= observed ${f1(obs[g])} %: ${f1(ge(g), 0)} %)`).join(' / ')};  some tercile >= +10 %: ${f1(anyGe10, 0)} %;  middle-tercile slope b ${f3(pct(sl, 0.5))} [${f3(pct(sl, 0.05))}, ${f3(pct(sl, 0.95))}] (<= observed ${f3(obsSlope)}: ${f1(slLe, 0)} %)`);
    summary.push({ n, lab, mid: ge(1), any: anyGe10, med: pct(col(1), 0.5), sl: slLe });
  }
}
P('\nsummary: simulated worlds under the fitted R6 model (R6 the right rule up to fitting noise; with drift, the level moves between training and held-out years):');
P('  median R6 vs R1 in the middle tercile; share where the middle tercile loses at least as much as observed; where some tercile loses >= 10 %; where the middle-tercile slope is at most the observed one');
for (const s of summary) P(`  NTR ${s.n}, ${s.lab}: median ${f1(s.med)} %, middle >= observed ${f1(s.mid, 0)} %, any tercile >= 10 % ${f1(s.any, 0)} %, slope <= observed ${f1(s.sl, 0)} %`);
fs.writeFileSync(path.join(__dirname, 'article3-midtercile.out.txt'), out.join('\n') + '\n');
