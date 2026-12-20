// S191: the gap between the lag-1 and the all-years rescaled noise (S181/S183: 0.19 against 0.44), split by company size, and three
// noise models for a chain-ladder ultimate U of a row with volume v = w p:  M0 constant nu (Var U | level = nu / v, S181),
// M1 power law nu0 / (w^kappa p) (S184), M2 year effect c + phi / v, M3 c + nu0 / (w^kappa p) (a year deviation with variance c that the projection carries whole,
// plus cell noise phi / v; the 1/p law of article 3, Proposition 5.1, holds for the cell noise about the year's own level).
// Run: node studies/runs/article3-yeareffect.js [B] (default 1000; output article3-yeareffect.out.txt). Same data, floor, filter,
// link ratios and statistic as article3-bootstrap.js (S183): y = v (U - m_j)^2 / (1 - a), a = v / V_j, rows with a < 0.9.
// Under a noise model with Var(U_i | company level) = s_i^2 (uncorrelated rows), E y_i = v_i [ s_i^2 (1 - 2 a_i) + sum_k a_k^2 s_k^2 ] / (1 - a_i)
// exactly (m_j the v-weighted mean); under M0 this is nu for every row. Fits: gamma-type IRLS on the rows (moment fit, no distribution assumed
// for inference; intervals by company bootstrap, link ratios kept, seed 20261222).
'use strict';
const E = require('../../app/engine.js');
const fs = require('fs'), path = require('path');
const sum = (x) => x.reduce((a, b) => a + b, 0);
const out = []; const P = (s = '') => { out.push(s); console.log(s); };
const B = +process.argv[2] || 1000;
const rowsAll = fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('GR')).map((l) => l.split(',').map(Number));
const cos = [...new Set(rowsAll.map((r) => r[0]))], cidx = new Map(cos.map((g, j) => [g, j])), JJ = cos.length, TT = 10, T0 = 1988, FLOOR = 0.1, COL = 5;
const Xl = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0))), Wl = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0)));
for (const r of rowsAll) { const [g, ay, lag, pr] = r, inc = r[COL]; if (pr / 1000 >= FLOOR && inc >= 0) { const j = cidx.get(g); Wl[lag][j][ay - T0] = pr / 1000; Xl[lag][j][ay - T0] = inc / pr; } }
const lagOf = (s) => TT - s;
const fl = Array(TT + 1).fill(1), F = Array(TT + 2).fill(1);
for (let b = 1; b <= 9; b++) { let n = 0, d = 0;
  for (let j = 0; j < JJ; j++) for (let s = 0; s <= TT - 1 - b; s++) if (Wl[b][j][s] > 0 && Wl[b + 1][j][s] > 0) { n += Wl[b][j][s] * Xl[b + 1][j][s]; d += Wl[b][j][s] * Xl[b][j][s]; }
  fl[b] = n / d; }
for (let a = 9; a >= 1; a--) F[a] = F[a + 1] * fl[a];
const pa = (a) => 1 / F[a];
const eligible = (j) => [0, 1, 2, 3, 4].filter((s) => Wl[lagOf(s)][j][s] > 0).length >= 3;
const meanPrem = (j) => { const v = []; for (let s = 0; s < TT; s++) if (Wl[lagOf(s)][j][s] > 0) v.push(Wl[lagOf(s)][j][s]); return sum(v) / v.length; };
const ids0 = [...Array(JJ).keys()].filter(eligible);
const t1 = ids0.map(meanPrem).sort((a, b) => a - b), q1 = t1[Math.floor(t1.length / 3)], q2 = t1[Math.floor(2 * t1.length / 3)];
const terc = (j) => { const z = meanPrem(j); return z < q1 ? 0 : z < q2 ? 1 : 2; };
const bucket = (a) => (a === 1 ? 0 : a <= 3 ? 1 : a <= 6 ? 2 : 3);
const KEYS = ['a=1', 'a=2-3', 'a=4-6', 'a=7-10'];
// per company: its rows (all cells, for the exact expectation) and the scored rows (a < 0.9)
function company(j) {
  const cells = [];
  for (let s = 0; s < TT; s++) { const lag = lagOf(s); if (Wl[lag][j][s] > 0) { const w = Wl[lag][j][s], p = pa(lag); cells.push({ w, p, v: w * p, U: Xl[lag][j][s] * F[lag], lag }); } }
  const V = sum(cells.map((c) => c.v)), m = sum(cells.map((c) => c.v * c.U)) / V;
  cells.forEach((c) => { c.a = c.v / V; c.y = c.v * (c.U - m) ** 2 / (1 - c.a); });
  return { j, t: terc(j), cells };
}
const C0 = ids0.map(company);
// expected y of each scored row under variance function s2(cell)
function expY(co, s2) { const S = sum(co.cells.map((c) => c.a * c.a * s2(c))); return co.cells.map((c) => (c.a < 0.9 ? c.v * (s2(c) * (1 - 2 * c.a) + S) / (1 - c.a) : NaN)); }
// gamma-type deviance of the scored rows under a model
const dev = (cos_, s2) => { let D = 0; for (const co of cos_) { const mu = expY(co, s2); co.cells.forEach((c, i) => { if (c.a < 0.9 && c.y > 0) D += 2 * (c.y / mu[i] - Math.log(c.y / mu[i]) - 1); }); } return D; };
// M2 is linear in (phi, c): E y = phi * 1 + c * g, g = v [ (1 - 2a) + sum a_k^2 ] / (1 - a); fit by IRLS with weights 1/mu^2
function fitM2(cos_) {
  const rows = []; for (const co of cos_) { const S = sum(co.cells.map((c) => c.a * c.a)); co.cells.forEach((c) => { if (c.a < 0.9) rows.push({ y: c.y, g: c.v * (1 - 2 * c.a + S) / (1 - c.a) }); }); }
  let phi = sum(rows.map((r) => r.y)) / rows.length, c = 0;
  for (let it = 0; it < 100; it++) {
    let a11 = 0, a12 = 0, a22 = 0, b1 = 0, b2 = 0;
    for (const r of rows) { const mu = Math.max(phi + c * r.g, 1e-9), wt = 1 / (mu * mu); a11 += wt; a12 += wt * r.g; a22 += wt * r.g * r.g; b1 += wt * r.y; b2 += wt * r.g * r.y; }
    const det = a11 * a22 - a12 * a12, np = (a22 * b1 - a12 * b2) / det, nc = (a11 * b2 - a12 * b1) / det;
    if (Math.abs(np - phi) + Math.abs(nc - c) < 1e-12) { phi = np; c = nc; break; } phi = np; c = nc;
  }
  return { phi, c };
}
// M1: nu0 / (w^kappa p); for fixed kappa, E y = nu0 * h, so nu0 = mean(y/h) (gamma MLE of a scale); kappa by grid on the deviance
function fitM1(cos_) {
  let best = null;
  for (let k = -0.2; k <= 1.5001; k += 0.01) {
    let num = 0, n = 0; for (const co of cos_) { const h = expY(co, (c) => 1 / (Math.pow(c.w, k) * c.p)); co.cells.forEach((c, i) => { if (c.a < 0.9) { num += c.y / h[i]; n++; } }); }
    const nu0 = num / n, D = dev(cos_, (c) => nu0 / (Math.pow(c.w, k) * c.p));
    if (!best || D < best.D) best = { kappa: k, nu0, D };
  }
  return best;
}
// M3 = M1 + M2 (bootstrap: not refitted, too slow): c + nu0 / (w^kappa p); for fixed kappa, E y = nu0 * h + c * g, linear; kappa by grid
function fitM3(cos_) {
  let best = null;
  for (let k = 0; k <= 1.5001; k += 0.02) {
    const rows = []; for (const co of cos_) { const h = expY(co, (c) => 1 / (Math.pow(c.w, k) * c.p)), g = expY(co, () => 1); co.cells.forEach((c, i) => { if (c.a < 0.9) rows.push({ y: c.y, h: h[i], g: g[i] }); }); }
    let n0 = sum(rows.map((r) => r.y / r.h)) / rows.length, cc = 0;
    for (let it = 0; it < 200; it++) { let a11 = 0, a12 = 0, a22 = 0, b1 = 0, b2 = 0;
      for (const r of rows) { const mu = Math.max(n0 * r.h + cc * r.g, 1e-9), wt = 1 / (mu * mu); a11 += wt * r.h * r.h; a12 += wt * r.h * r.g; a22 += wt * r.g * r.g; b1 += wt * r.h * r.y; b2 += wt * r.g * r.y; }
      const det = a11 * a22 - a12 * a12, nn = (a22 * b1 - a12 * b2) / det, nc = Math.max(0, (a11 * b2 - a12 * b1) / det);
      const done = Math.abs(nn - n0) + Math.abs(nc - cc) < 1e-12; n0 = nn; cc = nc; if (done) break; }
    const D = dev(cos_, (c) => cc + n0 / (Math.pow(c.w, k) * c.p));
    if (!best || D < best.D) best = { kappa: k, nu0: n0, c: cc, D };
  }
  return best;
}
function fitM0(cos_) { let num = 0, n = 0; for (const co of cos_) co.cells.forEach((c) => { if (c.a < 0.9) { num += c.y; n++; } }); return { nu: num / n }; }
// table: observed mean y, and model means, by tercile x lag group; plus the two headline numbers
function table(cos_, models) {
  const T = {}; const add = (k, o, ms) => { T[k] = T[k] || { n: 0, o: 0, m: models.map(() => 0) }; T[k].n++; T[k].o += o; ms.forEach((x, i) => (T[k].m[i] += x)); };
  for (const co of cos_) { const mus = models.map((s2) => expY(co, s2)); co.cells.forEach((c, i) => { if (c.a >= 0.9) return; const ms = mus.map((mu) => mu[i]), b = bucket(c.lag);
    add(`t${co.t + 1} ${KEYS[b]}`, c.y, ms); add(`all ${KEYS[b]}`, c.y, ms); add(`t${co.t + 1} all`, c.y, ms); add('all all', c.y, ms); }); }
  return T;
}
// the all-years fitted nu of E.fitBS: sum v (U - m)^2 / sum (n_j - 1) = (1 - a)-weighted mean of y
function fitBSnu(cos_) { let num = 0, den = 0; for (const co of cos_) { co.cells.forEach((c) => { num += c.v * (c.U - sum(co.cells.map((d) => d.v * d.U)) / sum(co.cells.map((d) => d.v))) ** 2; }); den += co.cells.length - 1; } return num / den; }
const f3 = (x) => x.toFixed(3);

P(`S191: lag-1 against all-years rescaled noise, by company size, and three noise models (CAS paid WC, cutoff 1997, ${C0.length} companies)`);
P(`developed shares p_a = ${[1, 2, 3, 4, 5].map((a) => pa(a).toFixed(3)).join(', ')} (a = 1..5); tercile cuts by mean premium ${q1.toFixed(2)} / ${q2.toFixed(2)} $M`);
const m0 = fitM0(C0), m1 = fitM1(C0), m2 = fitM2(C0), m3 = fitM3(C0);
P(`\nfits on all scored rows (a < 0.9):`);
P(`  M0 constant nu:            nu = ${f3(m0.nu)}   (E.fitBS's all-years nu: ${f3(fitBSnu(C0))}); gamma deviance ${dev(C0, (c) => m0.nu / c.v).toFixed(1)}`);
P(`  M1 nu0 / (w^kappa p):      kappa = ${m1.kappa.toFixed(2)}, nu0 = ${f3(m1.nu0)}; deviance ${m1.D.toFixed(1)}`);
P(`  M2 c + phi / (w p):        phi = ${f3(m2.phi)}, c = ${m2.c.toFixed(4)} (loss ratio^2; sd of a year deviation ${Math.sqrt(Math.max(m2.c, 0)).toFixed(3)}); deviance ${dev(C0, (c) => m2.c + m2.phi / c.v).toFixed(1)}`);
P(`  M3 c + nu0 / (w^kappa p): kappa = ${m3.kappa.toFixed(2)}, nu0 = ${f3(m3.nu0)}, c = ${m3.c.toFixed(4)}; deviance ${m3.D.toFixed(1)}`);
const MOD = [(c) => m0.nu / c.v, (c) => m1.nu0 / (Math.pow(c.w, m1.kappa) * c.p), (c) => m2.c + m2.phi / c.v, (c) => m3.c + m3.nu0 / (Math.pow(c.w, m3.kappa) * c.p)];
const T = table(C0, MOD);
P(`\nmean rescaled noise y by size tercile and seen-lag group: observed | M0 | M1 | M2 | M3 (model means over the same rows), n rows`);
for (const t of ['t1', 't2', 't3', 'all']) for (const k of [...KEYS, 'all']) { const r = T[`${t} ${k}`]; if (!r) continue;
  P(`  ${(t + ' ' + k).padEnd(11)} ${f3(r.o / r.n).padStart(6)} | ${r.m.map((x) => f3(x / r.n).padStart(6)).join(' | ')}   (${r.n})`); }
const ratio = (t, TT_) => { const a = TT_[`${t} a=1`], m = TT_[`${t} a=7-10`]; return { o: (a.o / a.n) / (m.o / m.n), m: a.m.map((x, i) => (x / a.n) / (m.m[i] / m.n)) }; };
P(`\nwithin-tercile gap, mean y at a = 1 over mean y at a = 7-10 (observed | M0 | M1 | M2 | M3):`);
for (const t of ['t1', 't2', 't3', 'all']) { const r = ratio(t, T); P(`  ${t.padEnd(4)} ${f3(r.o)} | ${r.m.map(f3).join(' | ')}`); }
// composition: the lag-1 mean with the tercile mix of all rows
const mixAll = ['t1', 't2', 't3'].map((t) => T[`${t} all`].n / T['all all'].n), mix1 = ['t1', 't2', 't3'].map((t) => T[`${t} a=1`].n / T['all a=1'].n);
const lag1Remix = sum(['t1', 't2', 't3'].map((t, i) => mixAll[i] * T[`${t} a=1`].o / T[`${t} a=1`].n));
P(`\ncomposition: tercile shares of the a = 1 rows ${mix1.map((x) => x.toFixed(2)).join(' / ')}, of all rows ${mixAll.map((x) => x.toFixed(2)).join(' / ')};`);
P(`  a = 1 mean re-weighted to the all-rows mix: ${f3(lag1Remix)} (unweighted ${f3(T['all a=1'].o / T['all a=1'].n)}); all-rows mean ${f3(T['all all'].o / T['all all'].n)}`);
// largest tercile: mean v of the rows by lag group
P(`\nmean premium w and volume v = w p of the scored rows, largest tercile: ` + KEYS.map((k, b) => { const r = []; C0.filter((co) => co.t === 2).forEach((co) => co.cells.forEach((c) => { if (c.a < 0.9 && bucket(c.lag) === b) r.push(c); })); return `${k} w ${(sum(r.map((c) => c.w)) / r.length).toFixed(1)}, v ${(sum(r.map((c) => c.v)) / r.length).toFixed(1)}`; }).join('; '));

// bootstrap over companies
function mulberry32(a) { return () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
const rnd = mulberry32(20261222);
const pct = (a, p) => { const x = [...a].filter(Number.isFinite).sort((u, v) => u - v); return x[Math.min(x.length - 1, Math.floor(p * x.length))]; };
const R = [];
for (let b = 0; b < B; b++) {
  const L = Array.from({ length: C0.length }, () => C0[Math.floor(rnd() * C0.length)]);
  const f2 = fitM2(L), f1 = fitM1(L), f0 = fitM0(L);
  const Tb = table(L, [(c) => f0.nu / c.v, (c) => f1.nu0 / (Math.pow(c.w, f1.kappa) * c.p), (c) => f2.c + f2.phi / c.v]);
  const g = (t) => { try { return ratio(t, Tb); } catch (e) { return { o: NaN, m: [NaN, NaN, NaN, NaN] }; } };
  R.push({ phi: f2.phi, c: f2.c, kappa: f1.kappa, dD: dev(L, (c) => f1.nu0 / (Math.pow(c.w, f1.kappa) * c.p)) - dev(L, (c) => f2.c + f2.phi / c.v),
    g1: g('t1').o, g2: g('t2').o, g3: g('t3').o, gall: g('all').o, p3: g('t3').m[2], pall: g('all').m[2] });
}
P(`\ncompany bootstrap, B = ${B}: statistic  2.5% / 50% / 97.5%`);
for (const [k, lab] of [['phi', 'M2 phi'], ['c', 'M2 c'], ['kappa', 'M1 kappa'], ['dD', 'deviance M1 - M2'], ['g1', 'gap t1 (obs)'], ['g2', 'gap t2 (obs)'], ['g3', 'gap t3 (obs)'], ['gall', 'gap all (obs)'], ['p3', 'gap t3 (M2)'], ['pall', 'gap all (M2)']]) {
  const v = R.map((r) => r[k]); P(`  ${lab.padEnd(18)} ${f3(pct(v, 0.025))} / ${f3(pct(v, 0.5))} / ${f3(pct(v, 0.975))}`); }
P(`  share c > 0: ${(R.filter((r) => r.c > 0).length / B).toFixed(3)};  share M2 deviance below M1: ${(R.filter((r) => r.dD > 0).length / B).toFixed(3)};  share gap t3 < 1: ${(R.filter((r) => r.g3 < 1).length / B).toFixed(3)}`);
fs.writeFileSync(path.join(__dirname, 'article3-yeareffect.out.txt'), out.join('\n') + '\n');
