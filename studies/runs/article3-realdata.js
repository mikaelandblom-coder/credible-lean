// Article 3 (paper/journal/a3/article.tex), real-data illustration: Part 1 Hachemeister (1975), Part 2 CAS Schedule P.
// Run: node studies/runs/article3-realdata.js (output: article3-realdata.out.txt).
//
// Part 1. The 5 states x 12 quarters of Hachemeister's bodily-injury data (app/data-sets.js). The fitted correlated model
//   (E.fitVC: one correlation rho, per-state sigma_j^2, tau^2; or E.fitBS: rho = 0, one sigma^2) is taken as TRUE, and read as the
//   cell model (M2) of the article: cov of the noise of cells (i,s), (j,t) = delta_st rho_ij sigma_i sigma_j / sqrt(w_is w_jt), rho_ij = rho.
//   (Its cohort-mean covariance is exactly the K-hat of fitVC: rho sigma_i sigma_j S_ij/(w_i* w_j*), S_ij = sum_t sqrt(w_it w_jt).)
//   For each state k as target: the best rule on the cells (d*) against the best rule on the claim-weighted state means (A c*);
//   price = (A c* - d*)' K (A c* - d*) in % of the cell predictor's error (Theorem 3.1(ii)), and the exact test of
//   Theorem 3.1(iii): K A c* constant over each state's quarters. The prices are AT FITTED MOMENTS: illustrative, not a test.
'use strict';
const E = require('../../app/engine.js');
const { X, w: W } = require('../../app/data-sets.js').hachemeister();
const sum = (x) => x.reduce((a, b) => a + b, 0);
const out = [];
const P = (s = '') => { out.push(s); console.log(s); };
const f = (x, d = 1) => x.toFixed(d);

// ---------- linear algebra (as in article3-numbers.js) ----------
function solveMat(A, B) {
  const n = A.length, m = B[0].length, M = A.map((r, i) => [...r, ...B[i]]);
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]];
    for (let r = 0; r < n; r++) if (r !== c) { const g = M[r][c] / M[c][c]; for (let k = c; k < n + m; k++) M[r][k] -= g * M[c][k]; }
  }
  return M.map((r, i) => r.slice(n).map((v) => v / r[i]));
}
const solve = (A, b) => solveMat(A, b.map((v) => [v])).map((r) => r[0]);
const mv = (K, x) => K.map((r) => r.reduce((s, v, j) => s + v * x[j], 0));
const dot = (x, y) => x.reduce((s, v, i) => s + v * y[i], 0);
const vsub = (x, y) => x.map((v, i) => v - y[i]);
const T_ = (A) => A[0].map((_, j) => A.map((r) => r[j]));
const mm = (A, B) => A.map((r) => B[0].map((_, j) => r.reduce((s, v, k) => s + v * B[k][j], 0)));
function blup(K, l) { // best unbiased weights (sum 1) for target covariances l
  const one = Array(K.length).fill(1), Kl = solve(K, l), K1 = solve(K, one), b = K1.map((v) => v / sum(K1));
  return Kl.map((v, i) => v + (1 - sum(Kl)) * b[i]);
}
const mse = (K, l, vy, d) => dot(d, mv(K, d)) - 2 * dot(d, l) + vy;
let worst = 0; const chk = (name, err, tol = 1e-7) => { worst = Math.max(worst, err); if (!(err < tol)) throw new Error(`${name}: ${err}`); };

// ---------- Part 1 ----------
const J = X.length, T = X[0].length, N = J * T, id = (j, t) => j * T + t;
// cell covariance of the fitted model: tau2 on the diagonal blocks of cohorts, M2 noise within a period
function cellCov(sigma2, rho, tau2) {
  const K = Array.from({ length: N }, () => Array(N).fill(0));
  for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) for (let t = 0; t < T; t++) {
    K[id(i, t)][id(j, t)] += (i === j ? 1 : rho) * Math.sqrt(sigma2[i] / W[i][t]) * Math.sqrt(sigma2[j] / W[j][t]);
    for (let s = 0; s < T; s++) if (i === j) K[id(i, s)][id(j, t)] += tau2;
  }
  return K;
}
const A = Array.from({ length: N }, () => Array(J).fill(0));
for (let j = 0; j < J; j++) { const ws = sum(W[j]); for (let t = 0; t < T; t++) A[id(j, t)][j] = W[j][t] / ws; }
function priceFor(K, tau2, k) {
  const l = Array(N).fill(0); for (let t = 0; t < T; t++) l[id(k, t)] = tau2;
  const dstar = blup(K, l), Kx = mm(mm(T_(A), K), A), lx = mm(T_(A), l.map((v) => [v])).map((r) => r[0]);
  const c = blup(Kx, lx), dc = A.map((r) => dot(r, c));
  const mC = mse(K, l, tau2, dstar), mM = mse(K, l, tau2, dc), diff = vsub(dc, dstar), quad = dot(diff, mv(K, diff));
  chk('Theorem 3.1(ii): quadratic form = difference of errors', Math.abs(quad - (mM - mC)) / mC);
  chk('Theorem 3.1(i): error of the means rule from the aggregated moments', Math.abs(mse(Kx, lx, tau2, c) - mM) / mC);
  const g = mv(K, dc); let spread = 0; const gscale = Math.max(...g.map(Math.abs));
  for (let i = 0; i < J; i++) { const col = []; for (let t = 0; t < T; t++) col.push(g[id(i, t)]); spread = Math.max(spread, Math.max(...col) - Math.min(...col)); }
  return { pct: 100 * quad / mC, typ: 100 * (Math.sqrt(mM / mC) - 1), mC, mM, relSpread: spread / gscale, quad, dstar, dc, c };
}

P('Article 3, real-data illustration, Part 1: Hachemeister (1975), 5 states x 12 quarters (1970 Q3 - 1973 Q2), weights = claim counts.');
P('The fitted model is taken as the truth (cell model (M2): rho_ij = rho, sigma_jt^2 = sigma_j^2 / w_jt); target = the level of each state in turn.');
P('price = excess error of the best rule on the claim-weighted state means over the best rule on all 60 cells, in % of the cell predictor\'s error;');
P('typical error = % more typical error (square root of the error ratio). Test = Theorem 3.1(iii): K A c* constant over each state\'s quarters');
P('(relative spread = max over states of the range over quarters, over the largest entry of K A c*; zero iff the price is zero).');
const wt = W.map(sum);
P(`\nstate claim totals w_j*  ${wt.join(' ')}   (shares ${wt.map((x) => f(100 * x / sum(wt), 1)).join(' ')} %)`);

const vc = E.fitVC({ X, w: W }), bs = E.fitBS({ X, w: W });
const fits = [
  [`correlated BS (fitVC): rho ${f(vc.rho, 3)}, tau2 ${f(vc.tau2, 0)}, sigma_j^2/1e6 ${vc.sigma2.map((x) => f(x / 1e6, 1)).join(' ')}`, vc.sigma2, vc.rho, vc.tau2],
  [`Buhlmann-Straub (fitBS): rho 0, tau2 ${f(bs.tau2, 0)}, sigma^2/1e6 ${f(bs.sigma2 / 1e6, 1)} (one for all)`, Array(J).fill(bs.sigma2), 0, bs.tau2],
];
const prices = [];
for (const [label, s2, rho, t2] of fits) {
  P(`\n${label}`);
  P('target state   price %   typical error %   cell error   means error   K A c* spread   zero by test?');
  const K = cellCov(s2, rho, t2);
  for (let k = 0; k < J; k++) {
    const r = priceFor(K, t2, k), zero = r.pct < 1e-9, flat = r.relSpread < 1e-9;
    if (zero !== flat) throw new Error(`Theorem 3.1(iii) fails: state ${k + 1}, price ${r.pct}%, spread ${r.relSpread}`);
    prices.push(r.pct);
    P(`  ${k + 1}            ${f(r.pct, 3).padStart(8)} ${f(r.typ, 3).padStart(12)} ${r.mC.toExponential(3).padStart(14)} ${r.mM.toExponential(3).padStart(12)} ${r.relSpread.toExponential(2).padStart(12)}      ${zero ? 'yes' : 'no'}`);
  }
}
P('\nTheorem 3.1(iii) held for every state and both fits (price zero iff K A c* is constant over each state\'s quarters).');

// ---------- Part 1b: the same prices under the common-shock model (S) at moment-fitted parameters (review 2026-12-21, item B1) ----------
// (S): cov of the noise of cells (i,s), (j,t) = delta_st (c + delta_ij sigma_j^2 / w_jt), the shared part c the same for every pair of states
// (C = c 11', as in Example 3.4's (S) columns). Moment fit, no tuning (the engine has no fitter for (S)):
//   r_jt = X_jt - m_j (residuals from the claim-weighted state mean): c-hat = mean over state pairs of sum_t r_it r_jt / (T-1), truncated at 0;
//   sigma_j^2-hat = mean_t w_jt (r_jt^2 T/(T-1) - c-hat), floored at 1e-9 (state 5 hits the floor); tau^2-hat from the spread of
//   the state means, E sum_j (m_j - mbar)^2 = (J-1) tau^2 + tr(Q Sigma_m), Q = I - 11'/J, Sigma_m the noise covariance of the means.
function fitShock() {
  const m = X.map((r, j) => sum(r.map((x, t) => x * W[j][t])) / sum(W[j]));
  const r = X.map((row, j) => row.map((x) => x - m[j]));
  let cs = 0, np = 0;
  for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) { cs += sum(r[i].map((v, t) => v * r[j][t])) / (T - 1); np++; }
  const c = Math.max(0, cs / np);
  const s2 = r.map((row, j) => Math.max(1e-9, sum(row.map((v, t) => W[j][t] * (v * v * T / (T - 1) - c))) / T));
  // noise covariance of the claim-weighted means under (S)
  const Sm = Array.from({ length: J }, () => Array(J).fill(0));
  for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) for (let t = 0; t < T; t++)
    Sm[i][j] += (W[i][t] / sum(W[i])) * (W[j][t] / sum(W[j])) * (c + (i === j ? s2[i] / W[i][t] : 0));
  const mbar = sum(m) / J, ss = sum(m.map((v) => (v - mbar) ** 2));
  const trQS = sum(Sm.map((row, i) => row[i])) - sum(Sm.map((row) => sum(row))) / J;
  const tau2 = Math.max(0, (ss - trQS) / (J - 1));
  return { c, s2, tau2 };
}
function cellCovShock(s2, c, tau2) {
  const K = Array.from({ length: N }, () => Array(N).fill(0));
  for (let i = 0; i < J; i++) for (let j = 0; j < J; j++) for (let t = 0; t < T; t++) {
    K[id(i, t)][id(j, t)] += c + (i === j ? s2[i] / W[i][t] : 0);
    for (let s = 0; s < T; s++) if (i === j) K[id(i, s)][id(j, t)] += tau2;
  }
  return K;
}
const sh = fitShock();
P(`\nPart 1b. Common shock (S), moment-fitted: shared shock variance c ${f(sh.c, 0)} (the same for every pair of states), tau2 ${f(sh.tau2, 0)}, sigma_j^2/1e6 ${sh.s2.map((x) => f(x / 1e6, 1)).join(' ')}`);
P(`(for comparison the (M2) fit has rho ${f(vc.rho, 3)}, tau2 ${f(vc.tau2, 0)}; the shock c is an unmodelled calendar effect of the data, and Hachemeister's upward trend is part of it)`);
P('target state   price %   typical error %   cell error   means error   K A c* spread   zero by test?');
const Ks = cellCovShock(sh.s2, sh.c, sh.tau2), pricesS = [];
for (let k = 0; k < J; k++) {
  const r = priceFor(Ks, sh.tau2, k), zero = r.pct < 1e-9, flat = r.relSpread < 1e-9;
  if (zero !== flat) throw new Error(`Theorem 3.1(iii) fails under (S): state ${k + 1}, price ${r.pct}%, spread ${r.relSpread}`);
  pricesS.push(r.pct);
  P(`  ${k + 1}            ${f(r.pct, 3).padStart(8)} ${f(r.typ, 3).padStart(12)} ${r.mC.toExponential(3).padStart(14)} ${r.mM.toExponential(3).padStart(12)} ${r.relSpread.toExponential(2).padStart(12)}      ${zero ? 'yes' : 'no'}`);
}
P(`price under (S), range over the five target states: ${f(Math.min(...pricesS), 3)} to ${f(Math.max(...pricesS), 3)} % of the cell predictor's error (under (M2): ${f(Math.min(...prices.slice(0, J)), 3)} to ${f(Math.max(...prices.slice(0, J)), 3)} %)`);

// the volume pattern: shares of each state in the quarter's claims; do they drift or cross?
P('\nVolume pattern: each state\'s share of the quarter\'s claim count, in %, by quarter.');
P('quarter  ' + Array.from({ length: T }, (_, t) => String(t + 1).padStart(5)).join(''));
const share = X.map((_, j) => W[j].map((w, t) => 100 * w / sum(W.map((r) => r[t]))));
for (let j = 0; j < J; j++) P(`state ${j + 1} ` + share[j].map((x) => f(x, 1).padStart(5)).join(''));
P('\nPer state: its volume relative to its own mean volume, by quarter (1 = a typical quarter) -- proportional volumes mean these rows are equal.');
const rel = W.map((r) => r.map((w) => w / (sum(r) / T)));
for (let j = 0; j < J; j++) P(`state ${j + 1} ` + rel[j].map((x) => f(x, 2).padStart(5)).join(''));
// crossing of shares: does any pair of states change order in claim share between quarters?
let crossings = 0; const cr = [];
for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) for (let t = 1; t < T; t++)
  if ((share[i][t] - share[j][t]) * (share[i][t - 1] - share[j][t - 1]) < 0) { crossings++; cr.push(`${i + 1}/${j + 1}@q${t + 1}`); }
P(`\nshares that change order between consecutive quarters: ${crossings}${crossings ? ' (' + cr.join(', ') + ')' : ''}`);
const rng = share.map((r) => Math.max(...r) - Math.min(...r));
P(`range of each state's share over the 12 quarters (percentage points): ${rng.map((x) => f(x, 1)).join(' ')}`);
const cv = rel.map((r) => { const m = sum(r) / T; return Math.sqrt(sum(r.map((x) => (x - m) ** 2)) / T) / m; });
P(`coefficient of variation of each state's own volume over the 12 quarters: ${cv.map((x) => f(x, 2)).join(' ')}`);

// ---------- Part 2: CAS Schedule P, workers' compensation: immature years as chain-ladder ultimates (Section 5, Proposition 5.1) ----------
// Data and link ratios as in studies/runs/cas-bf.js (reserving backtest at the end of calendar year 1997: accident year s = 0..9 is seen at
// lag a = 10 - s; the target level is the lag-10 loss ratio). A company's row u = its accident year s; the chain-ladder ultimate
// U = X_a F_a has noise nu/(w p), p = p_a = 1/F_a the developed share, w the premium (Proposition 5.1: volume w p). No new fitting machinery:
// E.fitBS on the ultimates with weights w p gives sigma^2 (= nu) and tau^2; companies are uncorrelated and the row levels have no year effect
// (R = tau^2 11', the article's single-cohort case with theta^2 = 0). Taken as TRUE, the level of company j is estimated (credibility blend with
// the portfolio level) from: (a) all 10 years as ultimates with volume w p (the best rule, Proposition 5.1(ii)); (b) dropping the latest m years;
// (c) all years, the young ones entered as if mature (volume w: "treating young years as mature"). Errors under the fitted model; price = % more than (a).
const fs = require('fs'), path = require('path');
const rowsAll = fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('GR')).map((l) => l.split(',').map(Number));
const cos = [...new Set(rowsAll.map((r) => r[0]))], cidx = new Map(cos.map((g, j) => [g, j])), JJ = cos.length, TT = 10, T0 = 1988, FLOOR = 0.1;
function immature(col, name) {
  const Xl = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0))), Wl = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0)));
  for (const r of rowsAll) { const [g, ay, lag, pr] = r, inc = r[col]; if (pr / 1000 >= FLOOR && inc >= 0) { const j = cidx.get(g); Wl[lag][j][ay - T0] = pr / 1000; Xl[lag][j][ay - T0] = inc / pr; } }
  const lagOf = (s) => TT - s;
  const fl = Array(TT + 1).fill(1), F = Array(TT + 2).fill(1);
  for (let b = 1; b <= 9; b++) {
    let n = 0, d = 0;
    for (let j = 0; j < JJ; j++) for (let s = 0; s <= TT - 1 - b; s++) if (Wl[b][j][s] > 0 && Wl[b + 1][j][s] > 0) { n += Wl[b][j][s] * Xl[b + 1][j][s]; d += Wl[b][j][s] * Xl[b][j][s]; }
    fl[b] = n / d;
  }
  for (let a = 9; a >= 1; a--) F[a] = F[a + 1] * fl[a];
  const pa = (a) => 1 / F[a];
  P(`\n== CAS Schedule P, workers' compensation, ${name} triangle, cutoff 1997 ==`);
  P('developed share p_a = 1/F_a by seen lag a = 1..9 (accident year 1997..1989; lag 10 = 1988 is taken as developed):');
  P('  ' + [1, 2, 3, 4, 5, 6, 7, 8, 9].map((a) => `a=${a}: ${pa(a).toFixed(3)}`).join('  '));
  // companies: >= 3 valid accident years among s = 0..4 (so that every scenario below leaves each company some mature data)
  const ids = cos.map((_, j) => j).filter((j) => [0, 1, 2, 3, 4].filter((s) => Wl[lagOf(s)][j][s] > 0).length >= 3);
  const U = (j, s) => (Wl[lagOf(s)][j][s] > 0 ? Xl[lagOf(s)][j][s] * F[lagOf(s)] : null);
  const w = (j, s) => Wl[lagOf(s)][j][s], pp = (s) => pa(lagOf(s));
  const nrows = sum(ids.map((j) => [...Array(TT).keys()].filter((s) => U(j, s) !== null).length));
  P(`${ids.length} of ${JJ} companies (>= 3 valid accident years among 1988-92), ${nrows} company-years.`);
  // fit: Buhlmann-Straub on the ultimates, volume w p
  const d = { X: ids.map((j) => [...Array(TT).keys()].map((s) => U(j, s) ?? 0)), w: ids.map((j) => [...Array(TT).keys()].map((s) => (U(j, s) === null ? 0 : w(j, s) * pp(s)))) };
  const fit = E.fitBS(d), nu = fit.sigma2, t2 = fit.tau2;
  P(`fitted (E.fitBS on the ultimates, volume w p): nu = sigma^2 = ${nu.toFixed(4)} (loss ratio^2 x $M), tau^2 = ${t2.toFixed(4)}`);
  // diagnostic: is the noise of the ultimate proportional to 1/(w p)?  v (U - m_j)^2 / (1 - a_s) has expectation nu for every row (no year effect), a_s = v_s / v_j*.
  const m = E.cohortMeans(d).m, vstar = d.w.map(sum);
  const bucket = (a) => (a === 1 ? 'a=1' : a <= 3 ? 'a=2-3' : a <= 6 ? 'a=4-6' : 'a=7-10');
  const acc = {};
  ids.forEach((j, i) => { for (let s = 0; s < TT; s++) if (d.w[i][s] > 0) {
    const v = d.w[i][s], a = v / vstar[i], k = bucket(lagOf(s)); acc[k] = acc[k] || [0, 0];
    if (a < 0.9) { acc[k][0] += v * (d.X[i][s] - m[i]) ** 2 / (1 - a); acc[k][1]++; } } });
  P('check of the volume rule w p: nu estimated from the rows of each seen-lag group (constant if the noise is proportional to 1/(w p)):');
  P('  ' + ['a=1', 'a=2-3', 'a=4-6', 'a=7-10'].map((k) => `${k}: ${(acc[k][0] / acc[k][1]).toFixed(3)} (n=${acc[k][1]})`).join('   '));
  // scenarios: per-company error of the blend, premium-weighted over companies
  const J2 = ids.length;
  function scenario(keep, asMature) {
    // keep(s): which accident years are used. precision of company mean: Pi = sum v (true), as-mature weights w.
    const pi = ids.map((j) => sum([...Array(TT).keys()].filter((s) => U(j, s) !== null && keep(s)).map((s) => w(j, s) * pp(s))));
    const piW = ids.map((j) => sum([...Array(TT).keys()].filter((s) => U(j, s) !== null && keep(s)).map((s) => w(j, s))));
    const trueVar = asMature
      ? ids.map((j, i) => nu * sum([...Array(TT).keys()].filter((s) => U(j, s) !== null && keep(s)).map((s) => w(j, s) / pp(s))) / piW[i] ** 2)
      : pi.map((x) => nu / x);
    const assumed = asMature ? piW.map((x) => nu / x) : trueVar;
    const Ka = assumed.map((v, i) => assumed.map((_, k) => (i === k ? t2 + v : 0)));
    const { b, z } = E.bestBlendWeights(Ka, t2);
    const Kt = trueVar.map((v, i) => trueVar.map((_, k) => (i === k ? t2 + v : 0)));
    return ids.map((_, jj) => {
      const c = b.map((x, i) => (1 - z[jj]) * x + (i === jj ? z[jj] : 0));
      return dot(c, mv(Kt, c)) - 2 * c[jj] * t2 + t2;
    });
  }
  const all = (s) => true, base = scenario(all, false);
  // premium weight of a company: its total premium (all years used)
  const pw = ids.map((j) => sum([...Array(TT).keys()].map((s) => w(j, s))));
  const wavg = (e) => sum(e.map((x, i) => x * pw[i])) / sum(pw);
  const bw = wavg(base);
  P(`\nerror of the level estimate, premium-weighted over the ${J2} companies, in units of tau^2: best rule (a) ${(bw / t2).toFixed(4)}`);
  P('rule                                         price %   % more typical error   per company: median, 90th pct of error / best');
  const q = (a, p) => { const x = [...a].sort((u, v) => u - v); return x[Math.min(x.length - 1, Math.floor(p * x.length))]; };
  const rows = [];
  for (const mm_ of [1, 2, 3, 5]) rows.push([`(b) drop the latest ${mm_} year${mm_ > 1 ? 's' : ''} (p_a <= ${pa(mm_).toFixed(2)})`, scenario((s) => s <= TT - 1 - mm_, false)]);
  rows.push(['(c) all years, young ones entered as mature (volume w)', scenario(all, true)]);
  const res = [];
  for (const [label, e] of rows) {
    const ratio = wavg(e) / bw, per = e.map((x, i) => x / base[i]);
    res.push({ label, ratio });
    P(`  ${label.padEnd(52)} ${(100 * (ratio - 1)).toFixed(2).padStart(7)} ${(100 * (Math.sqrt(ratio) - 1)).toFixed(2).padStart(10)} %      ${q(per, 0.5).toFixed(3)}, ${q(per, 0.9).toFixed(3)}`);
  }
  return res;
}
immature(5, 'paid');
// The incurred triangle is not used: its pooled development factors are below 1 for lags 1-3 (F_a = 0.96-1.0, i.e. p_a >= 1, outside the model
// of Section 5, which needs p in (0, 1]); see cas-bf.js, which notes that incurred barely develops. Paid is the line where development is real.
P(`\nlargest deviation in any identity checked: ${worst.toExponential(2)}`);
require('fs').writeFileSync(__dirname + '/article3-realdata.out.txt', out.join('\n') + '\n');
