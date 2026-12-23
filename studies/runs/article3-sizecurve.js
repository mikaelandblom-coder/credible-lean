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
// Run: node studies/runs/article3-sizecurve.js [B] [splits] (default 1000 5,3,7). On the library since 2026-12-23; the script that wrote the saved output: git show 7c1f9d7:studies/runs/article3-sizecurve.js
'use strict';
const L = require('./lib.js');
const { E, sum, dot, range } = L, P = console.log;
const B = +process.argv[2] || 1000, SPLITS = (process.argv[3] || '5,3,7').split(',').map(Number);
const cas = L.cas(), T = cas.T, F0 = L.casLinks(cas, range(cas.J));   // link ratios fixed: also for the resamples
let NTR;   // training years 0…NTR−1, set per split
const eligible = (j) => range(NTR).filter((s) => cas.w[T - s][j][s] > 0).length >= 3;
const latest = (list) => L.casLatest(cas, list, F0), train = (D) => L.keepYears(D, (s) => s < NTR);
const cells = (D, f) => D.w.map((r, i) => r.map((w, s) => (w > 0 ? f(w, s, i) : 0)));   // a weight for every observed cell
const compMean = (D) => D.w.map((r) => { const v = r.filter((w) => w > 0); return sum(v) / v.length; });   // training mean premium

// ---------------------------------------------------------------- exponents: quasi-Poisson on scaled squared deviations
// precision weights(kB, kW)[i][s]; the regressors [log company mean, log within] give the step; `only` fixes kW
function iterate(D, weights, regressors, start) {
  let k = start;
  for (let it = 0; it < 200; it++) {
    const v = weights(k), m = E.cohortMeans({ X: D.X, w: v }).m, y = [], rows = [];
    v.forEach((r, i) => { const all = sum(r); r.forEach((x, s) => { const a = x / all; if (x > 0 && a < 0.9) { y.push(x * (D.X[i][s] - m[i]) ** 2 / (1 - a)); rows.push([1, ...regressors(i, s)]); } }); });
    const step = L.quasiPoisson(rows, y).slice(1), next = k.map((x, a) => x - (step[a] || 0));
    const done = sum(next.map((x, a) => Math.abs(x - k[a]))) < 1e-9;
    k = next;
    if (done) break;
  }
  return k;
}
const fitKappa = (D) => iterate(D, ([k]) => cells(D, (w, s) => w ** k * D.p[s]), (i, s) => [Math.log(D.w[i][s])], [1])[0];
const prec2 = (D, cm, kB, kW) => cells(D, (w, s, i) => cm[i] ** kB * (w / cm[i]) ** kW * D.p[s]);
function fitTwo(D, fixW) {
  const cm = compMean(D);
  const [kB, kW] = iterate(D, ([b, w]) => prec2(D, cm, b, w), (i, s) => (fixW ? [Math.log(cm[i])] : [Math.log(cm[i]), Math.log(D.w[i][s] / cm[i])]), [1, 1]);
  return { kB, kW, cm };
}
function halfKappas(D) {
  const cm = compMean(D), cref = [...cm].sort((u, v) => u - v)[Math.floor(cm.length / 2)];
  const sub = (keep) => { const ii = range(cm.length).filter((i) => keep(cm[i])); return fitKappa({ ...D, w: ii.map((i) => D.w[i]), X: ii.map((i) => D.X[i]) }); };
  return { all: fitKappa(D), S: sub((c) => c <= cref), L: sub((c) => c > cref), cref, cm };
}

// ---------------------------------------------------------------- the rules (Bühlmann–Straub on given precision weights) and their scores
const bs = (D, w) => { const f = L.fit('BS/1')({ X: D.X, w }); return { z: f.z, xb: f.means, mu: f.mu, m: f.rates }; };
const rule = (D, k) => bs(D, cells(D, (w, s) => w ** k * D.p[s])), rule6 = (D, f) => bs(D, prec2(D, f.cm, f.kB, 1));
const later = (D) => { const t = L.keepYears(D, (s) => s >= NTR); return { T: t.X.map((x, i) => (sum(t.w[i]) > 0 ? L.wmean(x, t.w[i]) : NaN)), W: t.w.map(sum) }; };
const terciles = (cm, y) => { const idx = range(cm.length).filter((i) => Number.isFinite(y[i])).sort((a, b) => cm[a] - cm[b]), n = idx.length; return [0, 1, 2].map((g) => idx.slice(Math.floor(g * n / 3), Math.floor((g + 1) * n / 3))); };
const scaleC = (R, y, ii) => { const d = ii.map((i) => R.z[i] * (R.xb[i] - R.mu)); return dot(d, ii.map((i) => y[i] - R.mu)) / dot(d, d); };
const mse = (R, y, ii, w) => L.wmean(ii.map((i) => (y[i] - R.m[i]) ** 2), ii.map((i) => (w ? w[i] : 1)));
const dp = (R, S, y, ii, w) => 100 * (mse(R, y, ii, w) / mse(S, y, ii, w) - 1);   // R against S in %

function split(n) {
  NTR = n;
  const ids = range(cas.J).filter(eligible), ay = (a, b) => `${cas.ay0 + a}-${String(cas.ay0 + b).slice(2)}`;
  const full = latest(ids), D = train(full), hk = halfKappas(D), R1 = rule(D, 1), R2 = rule(D, hk.all), { T: y, W } = later(full), tt = terciles(hk.cm, y), all = range(ids.length).filter((i) => Number.isFinite(y[i]));
  P(`\n######## split ${ay(0, NTR - 1)} -> ${ay(NTR, T - 1)}: ${ids.length} companies`);
  P(`exponent fitted on all: ${hk.all.toFixed(3)};  smaller half (mean premium <= ${hk.cref.toFixed(2)} $M): ${hk.S.toFixed(3)};  larger half: ${hk.L.toFixed(3)};  difference L - S ${(hk.L - hk.S).toFixed(3)}`);
  const dk = L.bootstrap(ids, B, 20261221, (l) => { const h = halfKappas(train(latest(l))); return h.L - h.S; }), i3 = L.interval(dk);
  P(`  company bootstrap (B = ${B}) of L - S: median ${i3.mid.toFixed(3)} [${i3.lo.toFixed(3)}, ${i3.hi.toFixed(3)}], share > 0: ${(100 * dk.filter((x) => x > 0).length / B).toFixed(0)} %`);
  P('per size tercile (training mean premium): mean z of R1 (w p) and R2 (w^k p); held-out scale c of each rule\'s z (1 = right on average); per-company held-out MSE, R2 vs R1');
  const t2 = fitTwo(D, false), t1 = fitTwo(D, true), R6 = rule6(D, t1);
  P(`two exponents (joint fit): between companies kB = ${t2.kB.toFixed(3)}, within a company kW = ${t2.kW.toFixed(3)};  kW fixed at 1: kB = ${t1.kB.toFixed(3)}`);
  P(`R6 (w p within, size in z) against R1: per company ${dp(R6, R1, y, all).toFixed(1)} %, premium-weighted ${dp(R6, R1, y, all, W).toFixed(1)} %;  R2 against R1: ${dp(R2, R1, y, all).toFixed(1)} %, ${dp(R2, R1, y, all, W).toFixed(1)} %;  R6 by tercile vs R1: ${tt.map((ii) => dp(R6, R1, y, ii).toFixed(1) + ' %').join(' / ')}`);
  const bt = L.bootstrap(ids, B, 20261223, (l) => {
    const f = latest(l), d = train(f), f1 = fitTwo(d, true), f2 = fitTwo(d, false), r1 = rule(d, 1), r6 = rule6(d, f1), o = later(f), ok = range(l.length).filter((i) => Number.isFinite(o.T[i]));
    return { kB: f2.kB, kW: f2.kW, pc: dp(r6, r1, o.T, ok), pw: dp(r6, r1, o.T, ok, o.W), t: terciles(f1.cm, o.T).map((ii) => dp(r6, r1, o.T, ii)) };
  });
  const ci = (f) => { const i = L.interval(bt.map(f)); return `${i.mid.toFixed(2)} [${i.lo.toFixed(2)}, ${i.hi.toFixed(2)}]`; }, sh = (f) => `${(100 * bt.map(f).filter((v) => v < 0).length / B).toFixed(0)} %`;
  P(`  bootstrap (B = ${B}, refit on each resample): kB ${ci((x) => x.kB)}, kW ${ci((x) => x.kW)};  R6 vs R1 per company ${ci((x) => x.pc)} % (better in ${sh((x) => x.pc)}), premium-weighted ${ci((x) => x.pw)} % (better in ${sh((x) => x.pw)});  terciles ${[0, 1, 2].map((g) => `${ci((x) => x.t[g])} % (${sh((x) => x.t[g])})`).join(' / ')}`);
  const swap = (Rx, Rz) => ({ m: Rx.xb.map((x, i) => Rz.z[i] * x + (1 - Rz.z[i]) * Rz.mu) });
  tt.forEach((ii, g) => {
    const mean = (a) => sum(ii.map((i) => a[i])) / ii.length;
    P(`  tercile ${g + 1} (n = ${ii.length}, mean premium ${mean(hk.cm).toFixed(2)} $M): z R1 ${mean(R1.z).toFixed(3)}, R2 ${mean(R2.z).toFixed(3)};  c R1 ${scaleC(R1, y, ii).toFixed(2)}, R2 ${scaleC(R2, y, ii).toFixed(2)};  MSE R2 vs R1 ${dp(R2, R1, y, ii).toFixed(1)} %;  split: R1 means with R2's z ${dp(swap(R1, R2), R1, y, ii).toFixed(1)} %, R2 means with R1's z ${dp(swap(R2, R1), R1, y, ii).toFixed(1)} %`);
  });
}
L.study({ S: 'S188', seed: [20261221, 20261223] }, () => SPLITS.forEach(split));
