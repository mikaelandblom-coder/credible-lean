// S184: size-dependent noise in article 3's immature-years model (S181 Part 2, article3-realdata.js immature()).
// Run: node studies/runs/article3-sizenoise.js [B] (default 1000; output article3-sizenoise.out.txt). Illustrative, at fitted moments.
// S183 found the by-seen-lag nu-hat rising ~30x with company size, so constant nu in "noise nu/(w p)" is a poor description.
// Model here: noise of the chain-ladder ultimate of cell (j,s) = nu0 / (w^kappa p), w = the cell's premium ($M), p = developed share
// (kappa = 1: S181; kappa = 0: noise does not fall with size). Equivalent: nu(w) = nu0 w^(1-kappa) in nu(w)/(w p).
// Fit of kappa: with trial precision v = w^k' p, y = v (U - m_j)^2 / (1 - a) (a = v/v_j*, rows a < 0.9, as S181/S183) has E y = nu0 w^(k'-kappa),
// so the slope b1 of log E y on log w gives kappa = k' - b1 (b1 by quasi-Poisson regression, log link, so no log-of-chi-square bias); iterate k' <- kappa
// to b1 = 0. nu0 and tau^2 then from E.fitBS with weights w^kappa p. Interval: bootstrap over companies (as S183 A: 83 resampled, link ratios fixed;
// B: all 132 resampled, link ratios re-estimated, filter applied). Part 2 as in S181 with this model as the TRUE one.
'use strict';
const E = require('../../app/engine.js');
const fs = require('fs'), path = require('path');
const sum = (x) => x.reduce((a, b) => a + b, 0);
const dot = (x, y) => x.reduce((s, v, i) => s + v * y[i], 0);
const mv = (K, x) => K.map((r) => r.reduce((s, v, j) => s + v * x[j], 0));
const out = []; const P = (s = '') => { out.push(s); console.log(s); };
const B = +process.argv[2] || 1000;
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
const eligible = (j) => [0, 1, 2, 3, 4].filter((s) => Wl[lagOf(s)][j][s] > 0).length >= 3;
const meanPrem = (j) => { const v = []; for (let s = 0; s < TT; s++) if (Wl[lagOf(s)][j][s] > 0) v.push(Wl[lagOf(s)][j][s]); return sum(v) / v.length; };
const F0 = linkF([...Array(JJ).keys()]), ids0 = [...Array(JJ).keys()].filter(eligible);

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
const rnd = mulberry32(20261221);
const pick = (arr) => Array.from({ length: arr.length }, () => arr[Math.floor(rnd() * arr.length)]);
const pct = (a, p) => { const x = [...a].filter(Number.isFinite).sort((u, v) => u - v); return x[Math.min(x.length - 1, Math.floor(p * x.length))]; };

P('S184: size-dependent noise, noise nu0 / (w^kappa p), in the immature-years model of article 3 (CAS Schedule P workers\' comp, paid, cutoff 1997)');
const D0 = dataOf(ids0, F0);
// ---- Part 1: kappa ----
const kc = fitKappa(D0, cellSize(D0)), kco = fitKappa(D0, (i, s) => meanPrem(D0.list[i]));
const fk = fitAt(D0, kc), f1 = fitAt(D0, 1);
P(`\n== Part 1: fit of kappa (83 companies, ${sum(D0.X.map((r, i) => r.filter((_, s) => D0.has(D0.list[i], s)).length))} company-years) ==`);
P(`kappa (size = the cell's premium w, as in the model): ${kc.toFixed(3)}   [size = company mean premium instead: ${kco.toFixed(3)}]   (kappa = 1 is S181's model; 0 = no gain from size)`);
P(`fit at kappa-hat: nu0 = ${fk.nu0.toFixed(4)} (noise = nu0 / (w^kappa p)), tau^2 = ${fk.t2.toFixed(4)};  at kappa = 1 (S181): nu = ${f1.nu0.toFixed(4)}, tau^2 = ${f1.t2.toFixed(4)}`);
// check by size tercile of the cell premium: nu(w) = E y at kappa=1, fitted line vs tercile means
{ const { y, sz } = rowsAt(D0, 1, cellSize(D0)); const idx = y.map((_, i) => i).sort((a, b) => sz[a] - sz[b]); const n = idx.length;
  P('check: mean of y = v (U-m)^2/(1-a) at kappa\' = 1 (estimates nu(w) = nu0 w^(1-kappa)) by terciles of the cell premium, against the fitted curve:');
  const b1 = slopeQP(sz, y); let b0 = 0; // refit b0 given b1: mean(y)/mean(w^b1)
  b0 = Math.log(sum(y) / sum(sz.map((x) => Math.pow(x, b1))));
  for (let g = 0; g < 3; g++) { const ii = idx.slice(Math.floor(g * n / 3), Math.floor((g + 1) * n / 3)); const my = sum(ii.map((i) => y[i])) / ii.length, mw = sum(ii.map((i) => sz[i])) / ii.length, fit = sum(ii.map((i) => Math.exp(b0) * Math.pow(sz[i], b1))) / ii.length;
    P(`  tercile ${g + 1}: mean premium ${mw.toFixed(2)} $M, n=${ii.length}: nu-hat ${my.toFixed(3)}, fitted ${fit.toFixed(3)}`); }
  P(`  (slope of log nu on log w = ${b1.toFixed(3)} = 1 - kappa)`); }
// bootstrap
function boot(label, gen) {
  const ks = [];
  for (let b = 0; b < B; b++) { const { D } = gen(); ks.push(fitKappa(D, cellSize(D))); }
  P(`${label}: kappa mean ${(sum(ks) / ks.length).toFixed(3)}, 95% interval ${pct(ks, 0.025).toFixed(3)} .. ${pct(ks, 0.975).toFixed(3)}, median ${pct(ks, 0.5).toFixed(3)}; share of replicates with kappa < 1: ${(ks.filter((k) => k < 1).length / ks.length).toFixed(3)}, with kappa < 0.5: ${(ks.filter((k) => k < 0.5).length / ks.length).toFixed(3)}, kappa < 0: ${(ks.filter((k) => k < 0).length / ks.length).toFixed(3)}`);
  return ks;
}
P(`\nbootstrap over companies, B = ${B}, seed 20261221:`);
const kA = boot('A: 83 companies resampled, link ratios fixed', () => ({ D: dataOf(pick(ids0), F0) }));
const kB = boot('B: all 132 resampled, link ratios re-estimated, filter applied', () => { const l = pick([...Array(JJ).keys()]); return { D: dataOf(l.filter(eligible), linkF(l)) }; });

// ---- Part 2 ----
function part2(D, kTrue, label, T2fit) {
  const ids = D.list, J2 = ids.length, { nu0, t2 } = fitAt(D, kTrue);
  const cell = (j, s) => D.has(j, s);
  const prec = (j, s, k) => Math.pow(D.w(j, s), k) * D.p(s);      // 1/(true noise) at exponent k, incl. p
  // scenario: used years keep(s); analyst's assumed noise variance per row (as function), true noise variance nu0/(w^kTrue p)
  function scenario(keep, assumedPrec) {
    const trueVarRow = (j, s) => nu0 / prec(j, s, kTrue);
    const rows = ids.map((j) => D.S.filter((s) => cell(j, s) && keep(s)));
    const pi = ids.map((j, i) => sum(rows[i].map((s) => assumedPrec(j, s))));
    const trueVar = ids.map((j, i) => sum(rows[i].map((s) => assumedPrec(j, s) ** 2 * trueVarRow(j, s))) / pi[i] ** 2);
    const assumedVar = pi.map((x) => nu0 / x);
    const Ka = assumedVar.map((v, i) => assumedVar.map((_, k) => (i === k ? t2 + v : 0)));
    const { b, z } = E.bestBlendWeights(Ka, t2);
    const Kt = trueVar.map((v, i) => trueVar.map((_, k) => (i === k ? t2 + v : 0)));
    return ids.map((_, jj) => { const c = b.map((x, i) => (1 - z[jj]) * x + (i === jj ? z[jj] : 0)); return dot(c, mv(Kt, c)) - 2 * c[jj] * t2 + t2; });
  }
  const best = (j, s) => prec(j, s, kTrue), mature = (j, s) => Math.pow(D.w(j, s), kTrue), constNu = (j, s) => D.w(j, s) * D.p(s);
  const all = () => true, base = scenario(all, best);
  const pw = ids.map((j) => sum(D.S.filter((s) => cell(j, s)).map((s) => D.w(j, s))));
  const wavg = (e) => sum(e.map((x, i) => x * pw[i])) / sum(pw);
  const bw = wavg(base);
  P(`\n-- ${label}: true model kappa = ${kTrue.toFixed(3)}, nu0 = ${nu0.toFixed(4)}, tau^2 = ${t2.toFixed(4)}; best-rule error ${(bw / t2).toFixed(4)} tau^2`);
  P('rule                                                       price %   % more typical error   median, 90th pct of error / best');
  const q = (a, p) => { const x = [...a].sort((u, v) => u - v); return x[Math.min(x.length - 1, Math.floor(p * x.length))]; };
  const rows = [];
  for (const m of [1, 2, 3, 5]) rows.push([`(b) drop the latest ${m} year${m > 1 ? 's' : ''} (p_a <= ${D.p(TT - m).toFixed(2)})`, scenario((s) => s <= TT - 1 - m, best)]);
  rows.push(['(c) all years, young ones entered as mature (volume w^kappa)', scenario(all, mature)]);
  rows.push(['(d) all years, constant-nu rule (volume w p), size effect ignored', scenario(all, constNu)]);
  const res = [];
  for (const [lab, e] of rows) { const ratio = wavg(e) / bw, per = e.map((x, i) => x / base[i]); res.push(100 * (ratio - 1));
    P(`  ${lab.padEnd(58)} ${(100 * (ratio - 1)).toFixed(2).padStart(7)} ${(100 * (Math.sqrt(ratio) - 1)).toFixed(2).padStart(10)} %      ${q(per, 0.5).toFixed(3)}, ${q(per, 0.9).toFixed(3)}`); }
  return res;
}
P('\n== Part 2: price of dropping the latest m years / of entering young years as mature, size-dependent noise as the TRUE model ==');
P('(S181, constant nu, kappa = 1: drop 1/2/3/5 years 2.27 / 8.15 / 17.92 / 51.22 %, entered as mature 14.85 %; the kappa = 1 line below must reproduce it)');
part2(D0, 1, 'check: kappa = 1');
part2(D0, kc, 'point estimate');
part2(D0, Math.max(0, pct(kA, 0.025)), 'sensitivity: lower end of the interval A (kappa floored at 0)');
part2(D0, pct(kA, 0.975), 'sensitivity: upper end of the interval A');
part2(D0, 0, 'sensitivity: kappa = 0 (noise does not fall with size)');
fs.writeFileSync(path.join(__dirname, 'article3-sizenoise.out.txt'), out.join('\n') + '\n');
