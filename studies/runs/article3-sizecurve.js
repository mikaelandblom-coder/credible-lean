// S188: is the log noise variance curved in log size? (S185-S187: w^kappa p wins for small companies, loses for large ones.)
// Notes/size-exponent.md: with correct second moments the best rule beats w p for EVERY company, and to second order a correct power law
// with an estimated exponent cannot produce a sign change by size; a sign change needs the local exponent to change with size.
// This script (1) fits the exponent separately on the smaller and the larger half (training years only; company bootstrap of the difference),
// (2) per size tercile, the held-out scale c of each rule's credibility factor: c minimises sum_j (T_j - mu - c z_j (xbar_j - mu))^2;
// c < 1 = the rule gives the tercile too much credibility, c > 1 too little (the exact per-company excess is (tau^2 + N_j)(z_j - z*_j)^2).
// (4) the model the swap points to: Var X_js = nu0 c_j^-kB (w_js / c_j)^-kW / p_s, c_j the company's training mean premium: two exponents, between
//     companies (kB) and within a company over its years (kW), fitted jointly as fitKappa does (quasi-Poisson on scaled squared deviations); and rule
//     R6 = kW fixed at 1, kB fitted: weights c_j^(kB - 1) w_js p_s (Buhlmann-Straub with a company dispersion sigma_j^2 = nu0 c_j^(1 - kB)).
// (3) the two parts of that excess, swapped: R1's within-company means with R2's z (and collective mean), and R2's means with R1's z.
// Run: node studies/runs/article3-sizecurve.js [B] (default 1000; output article3-sizecurve.out.txt). Machinery copied from article3-sizeclass.js (S187).
'use strict';
const E = require('../../app/engine.js');
const fs = require('fs'), path = require('path');
const sum = (x) => x.reduce((a, b) => a + b, 0);
const dot = (x, y) => x.reduce((s, v, i) => s + v * y[i], 0);
const mv = (K, x) => K.map((r) => r.reduce((s, v, j) => s + v * x[j], 0));
const out = []; const P = (s = '') => { out.push(s); console.log(s); };
const B = +process.argv[2] || 1000;
let NTR = 5; // training years s = 0..NTR-1, set per split
const SPLITS = (process.argv[3] || '5,3,7').split(',').map(Number);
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
const halfKappas = (D) => { const cm = compMean(D), cref = [...cm].sort((u, v) => u - v)[Math.floor(cm.length / 2)];
  const sub = (keep) => { const ii = cm.map((c, i) => (keep(c) ? i : -1)).filter((i) => i >= 0); const Ds = { ...D, list: ii.map((i) => D.list[i]), Wm: ii.map((i) => D.Wm[i]), X: ii.map((i) => D.X[i]) }; return fitKappa(Ds, cellSize(Ds)); };
  return { all: fitKappa(D, cellSize(D)), S: sub((c) => c <= cref), L: sub((c) => c > cref), cref, cm }; };
const rule = (D, k) => { const w = D.Wm.map((r) => r.map((x, s) => (x > 0 ? Math.pow(x, k) * D.p(s) : 0))), bs = E.fitBS({ X: D.X, w }), pi = w.map(sum), xb = D.X.map((r, i) => sum(r.map((x, s) => x * w[i][s])) / pi[i]);
  const z = pi.map((p) => bs.tau2 / (bs.tau2 + bs.sigma2 / p)), mu = dot(z, xb) / sum(z); return { z, xb, mu, m: xb.map((x, i) => z[i] * x + (1 - z[i]) * mu), nu: bs.sigma2, t2: bs.tau2 }; };
const target = (D) => D.list.map((j) => { let a = 0, b = 0; for (let s = NTR; s < TT; s++) if (D.has(j, s)) { a += D.w(j, s) * D.U(j, s); b += D.w(j, s); } return b > 0 ? a / b : NaN; });
const terc = (cm, ok) => { const idx = cm.map((_, i) => i).filter(ok).sort((a, b) => cm[a] - cm[b]), n = idx.length; return [0, 1, 2].map((g) => idx.slice(Math.floor(g * n / 3), Math.floor((g + 1) * n / 3))); };
const scaleC = (R, T, ii) => { let a = 0, b = 0; for (const i of ii) { const d = R.z[i] * (R.xb[i] - R.mu); a += d * (T[i] - R.mu); b += d * d; } return a / b; };
const mse = (R, T, ii) => sum(ii.map((i) => (T[i] - R.m[i]) ** 2)) / ii.length;
for (const n of SPLITS) { NTR = n; ids0 = [...Array(JJ).keys()].filter(eligible); rnd = mulberry32(20261221);
  const TR = `${T0}-${String(T0 + NTR - 1).slice(2)}`, TE = `${T0 + NTR}-${String(T0 + TT - 1).slice(2)}`;
  const D = trainData(ids0, F0), Df = dataOf(ids0, F0), hk = halfKappas(D), R1 = rule(D, 1), R2 = rule(D, hk.all), T = target(Df), tt = terc(hk.cm, (i) => Number.isFinite(T[i]));
  P(`\n######## split ${TR} -> ${TE}: ${ids0.length} companies`);
  P(`exponent fitted on all: ${hk.all.toFixed(3)};  smaller half (mean premium <= ${hk.cref.toFixed(2)} $M): ${hk.S.toFixed(3)};  larger half: ${hk.L.toFixed(3)};  difference L - S ${(hk.L - hk.S).toFixed(3)}`);
  const dk = []; for (let b = 0; b < B; b++) { const Db = trainData(pick(ids0), F0), h = halfKappas(Db); dk.push(h.L - h.S); }
  P(`  company bootstrap (B = ${B}) of L - S: median ${pct(dk, 0.5).toFixed(3)} [${pct(dk, 0.025).toFixed(3)}, ${pct(dk, 0.975).toFixed(3)}], share > 0: ${(100 * dk.filter((x) => x > 0).length / B).toFixed(0)} %`);
  P('per size tercile (training mean premium): mean z of R1 (w p) and R2 (w^k p); held-out scale c of each rule\'s z (1 = right on average); per-company held-out MSE, R2 vs R1');
  const t2f = fitTwo(D, false), t1f = fitTwo(D, true);
  P(`two exponents (joint fit): between companies kB = ${t2f.kB.toFixed(3)}, within a company kW = ${t2f.kW.toFixed(3)};  kW fixed at 1: kB = ${t1f.kB.toFixed(3)}`);
  const rule6 = (Dx, f) => { const w = prec2(Dx, f.cm, f.kB, 1), bs = E.fitBS({ X: Dx.X, w }), pi = w.map(sum), xb = Dx.X.map((r, i) => sum(r.map((x, s) => x * w[i][s])) / pi[i]);
    const z = pi.map((q) => bs.tau2 / (bs.tau2 + bs.sigma2 / q)), mu = dot(z, xb) / sum(z); return { z, xb, mu, m: xb.map((x, i) => z[i] * x + (1 - z[i]) * mu) }; };
  const R6 = rule6(D, t1f), okT = (i) => Number.isFinite(T[i]), all = [...Array(ids0.length).keys()].filter(okT), Wt = (Dx) => Dx.list.map((j) => { let b = 0; for (let s = NTR; s < TT; s++) if (Dx.has(j, s)) b += Dx.w(j, s); return b; });
  const pw = (Rr, Tt, Wv, ii) => sum(ii.map((i) => Wv[i] * (Tt[i] - Rr.m[i]) ** 2)) / sum(ii.map((i) => Wv[i])), Wv0 = Wt(Df);
  P(`R6 (w p within, size in z) against R1: per company ${dp(mse(R6, T, all), mse(R1, T, all)).toFixed(1)} %, premium-weighted ${dp(pw(R6, T, Wv0, all), pw(R1, T, Wv0, all)).toFixed(1)} %;  R2 against R1: ${dp(mse(R2, T, all), mse(R1, T, all)).toFixed(1)} %, ${dp(pw(R2, T, Wv0, all), pw(R1, T, Wv0, all)).toFixed(1)} %;  R6 by tercile vs R1: ${tt.map((ii) => dp(mse(R6, T, ii), mse(R1, T, ii)).toFixed(1) + ' %').join(' / ')}`);
  { const a = { pc: [], pw: [], t: [[], [], []], kW: [], kB: [] }; rnd = mulberry32(20261223);
    for (let b = 0; b < B; b++) { const list = pick(ids0), Db = trainData(list, F0), Dfb = dataOf(list, F0), f1 = fitTwo(Db, true), f2 = fitTwo(Db, false), r1 = rule(Db, 1), r6 = rule6(Db, f1), Tb = target(Dfb), Wb = Wt(Dfb);
      const ok = [...Array(list.length).keys()].filter((i) => Number.isFinite(Tb[i])); a.pc.push(dp(mse(r6, Tb, ok), mse(r1, Tb, ok))); a.pw.push(dp(pw(r6, Tb, Wb, ok), pw(r1, Tb, Wb, ok))); a.kW.push(f2.kW); a.kB.push(f2.kB);
      terc(f1.cm, (i) => Number.isFinite(Tb[i])).forEach((ii, g) => a.t[g].push(dp(mse(r6, Tb, ii), mse(r1, Tb, ii)))); }
    const ci = (x) => `${pct(x, 0.5).toFixed(2)} [${pct(x, 0.025).toFixed(2)}, ${pct(x, 0.975).toFixed(2)}]`, sh = (x) => `${(100 * x.filter((v) => v < 0).length / B).toFixed(0)} %`;
    P(`  bootstrap (B = ${B}, refit on each resample): kB ${ci(a.kB)}, kW ${ci(a.kW)};  R6 vs R1 per company ${ci(a.pc)} % (better in ${sh(a.pc)}), premium-weighted ${ci(a.pw)} % (better in ${sh(a.pw)});  terciles ${a.t.map((x) => ci(x) + ' % (' + sh(x) + ')').join(' / ')}`); }
  const hyb = (Rx, Rz) => ({ m: Rx.xb.map((x, i) => Rz.z[i] * x + (1 - Rz.z[i]) * Rz.mu) }), H12 = hyb(R1, R2), H21 = hyb(R2, R1);
  tt.forEach((ii, g) => { const mz = (R) => sum(ii.map((i) => R.z[i])) / ii.length;
    P(`  tercile ${g + 1} (n = ${ii.length}, mean premium ${(sum(ii.map((i) => hk.cm[i])) / ii.length).toFixed(2)} $M): z R1 ${mz(R1).toFixed(3)}, R2 ${mz(R2).toFixed(3)};  c R1 ${scaleC(R1, T, ii).toFixed(2)}, R2 ${scaleC(R2, T, ii).toFixed(2)};  MSE R2 vs R1 ${dp(mse(R2, T, ii), mse(R1, T, ii)).toFixed(1)} %;  split: R1 means with R2's z ${dp(mse(H12, T, ii), mse(R1, T, ii)).toFixed(1)} %, R2 means with R1's z ${dp(mse(H21, T, ii), mse(R1, T, ii)).toFixed(1)} %`); });
}
fs.writeFileSync(path.join(__dirname, 'article3-sizecurve.out.txt'), out.join('\n') + '\n');
