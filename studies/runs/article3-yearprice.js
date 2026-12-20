// S192: S181's Part 2 prices (drop the latest 1/2/3/5 years; enter young years as mature) with a YEAR EFFECT in the true model (Finding 123),
// by company-size tercile. Run: node studies/runs/article3-yearprice.js (output article3-yearprice.out.txt). Illustrative, fitted moments, one triangle.
// True model for a chain-ladder ultimate U of cell (j,s) about the company level: Var = s2(w,p), rows uncorrelated, no distribution assumed.
//  M0 nu/(w p) (S181: nu = 0.4375); M2 c + phi/(w p) (S191: c = 0.0233, phi = 0.041); M3 c + nu0/(w^kappa p) (S191: 0.0133, 0.053, kappa 0.58);
//  M4 (a + phi/p)/w : the year part A = a/w proportional to 1/w within a company (S188: premium exponent near 1), cell part phi/(w p);
//  M5 a/w^kA + phi/(w p), kA fitted. M4, M5 fitted here by the S191 moment method (gamma IRLS on y = v (U-m)^2/(1-a)).
// Rules (error of the company-level blend, premium-weighted within tercile, model taken as true; price = % more than (a)):
//  (a) all years, weights 1/s2 (best); (b) drop the latest m years, best weights on the rest; (c) all years, young ones entered as mature
//  (the true variance law with p = 1 for every year: "volume w" of S181 in the year-effect form; the blend then assumes variance 1/pi); (d) S181's constant-nu rule, weights w p.
// tau^2: E.fitBS on the ultimates with the true precisions 1/s2 as weights. Data, floor, filter, link ratios as S181/S191.
'use strict';
const E = require('../../app/engine.js');
const fs = require('fs'), path = require('path');
const sum = (x) => x.reduce((a, b) => a + b, 0);
const dot = (x, y) => x.reduce((s, v, i) => s + v * y[i], 0);
const mv = (K, x) => K.map((r) => r.reduce((s, v, j) => s + v * x[j], 0));
const out = []; const P = (s = '') => { out.push(s); console.log(s); };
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
const ids = [...Array(JJ).keys()].filter(eligible);
const t1 = ids.map(meanPrem).sort((a, b) => a - b), q1 = t1[Math.floor(t1.length / 3)], q2 = t1[Math.floor(2 * t1.length / 3)];
const terc = (j) => { const z = meanPrem(j); return z < q1 ? 0 : z < q2 ? 1 : 2; };
const cellsOf = (j) => { const c = []; for (let s = 0; s < TT; s++) { const lag = lagOf(s); if (Wl[lag][j][s] > 0) { const w = Wl[lag][j][s], p = pa(lag); c.push({ s, w, p, v: w * p, U: Xl[lag][j][s] * F[lag], lag }); } } return c; };
const CO = ids.map((j) => { const cells = cellsOf(j), V = sum(cells.map((c) => c.v)), m = sum(cells.map((c) => c.v * c.U)) / V; const wb = sum(cells.map((c) => c.w)) / cells.length; cells.forEach((c) => { c.wbar = wb; c.a = c.v / V; c.y = c.v * (c.U - m) ** 2 / (1 - c.a); }); return { j, t: terc(j), cells }; });
const f3 = (x) => x.toFixed(3);
// ---- fit of M4 / M5 by the S191 moment method: E y = A-part * g + phi * h, with g, h the exact expectations (S191 expY) ----
function expY(co, s2) { const S = sum(co.cells.map((c) => c.a * c.a * s2(c))); return co.cells.map((c) => (c.a < 0.9 ? c.v * (s2(c) * (1 - 2 * c.a) + S) / (1 - c.a) : NaN)); }
const dev = (s2) => { let D = 0; for (const co of CO) { const mu = expY(co, s2); co.cells.forEach((c, i) => { if (c.a < 0.9 && c.y > 0) D += 2 * (c.y / mu[i] - Math.log(c.y / mu[i]) - 1); }); } return D; };
const SH5 = (kA) => (c) => 1 / Math.pow(c.w, kA);                       // A = a / w^kA
const SH6 = (kA) => (c) => Math.pow(c.wbar, 1 - kA) / c.w;               // A = a wbar^(1-kA) / w: exponent 1 within a company, kA across
function fitA(kA, sh = SH5) { // s2 = a * shape + phi / (w p), a, phi >= 0
  const rows = []; for (const co of CO) { const g = expY(co, sh(kA)), h = expY(co, (c) => 1 / c.v); co.cells.forEach((c, i) => { if (c.a < 0.9) rows.push({ y: c.y, g: g[i], h: h[i] }); }); }
  let phi = sum(rows.map((r) => r.y / r.h)) / rows.length, a = 0;
  for (let it = 0; it < 300; it++) { let a11 = 0, a12 = 0, a22 = 0, b1 = 0, b2 = 0;
    for (const r of rows) { const mu = Math.max(phi * r.h + a * r.g, 1e-9), wt = 1 / (mu * mu); a11 += wt * r.h * r.h; a12 += wt * r.h * r.g; a22 += wt * r.g * r.g; b1 += wt * r.h * r.y; b2 += wt * r.g * r.y; }
    const det = a11 * a22 - a12 * a12, np = Math.max(0, (a22 * b1 - a12 * b2) / det), na = Math.max(0, (a11 * b2 - a12 * b1) / det);
    const done = Math.abs(np - phi) + Math.abs(na - a) < 1e-13; phi = np; a = na; if (done) break; }
  return { kA, a, phi, D: dev((c) => a * sh(kA)(c) + phi / c.v) };
}
const m4 = fitA(1); const grid = (sh) => { let b = null; for (let k = 0; k <= 1.5001; k += 0.02) { const f = fitA(k, sh); if (!b || f.D < b.D) b = f; } return b; };
const m5 = grid(SH5), m6 = grid(SH6);
const M = [
  { name: 'M0 nu/(w p)  [S181]', s2: (c) => 0.4375 / c.v },
  { name: 'M2 c + phi/(w p)  [S191: c .0233, phi .041]', s2: (c) => 0.0233 + 0.041 / c.v },
  { name: 'M3 c + nu0/(w^k p)  [S191: c .0133, nu0 .053, k .58]', s2: (c) => 0.0133 + 0.053 / (Math.pow(c.w, 0.58) * c.p) },
  { name: `M4 (a + phi/p)/w, a ${m4.a.toFixed(4)}, phi ${m4.phi.toFixed(4)} [A ~ 1/w]`, s2: (c) => (m4.a + m4.phi / c.p) / c.w },
  { name: `M5 a/w^kA + phi/(w p), kA ${m5.kA.toFixed(2)}, a ${m5.a.toFixed(4)}, phi ${m5.phi.toFixed(4)}`, s2: (c) => m5.a * SH5(m5.kA)(c) + m5.phi / c.v },
  { name: `M6 a wbar^(1-kA)/w + phi/(w p) [A ~ 1/w within company], kA ${m6.kA.toFixed(2)}, a ${m6.a.toFixed(4)}, phi ${m6.phi.toFixed(4)}`, s2: (c) => m6.a * SH6(m6.kA)(c) + m6.phi / c.v },
];
P(`S192: S181's prices with a year effect in the true model, by size tercile (CAS paid WC, cutoff 1997, ${CO.length} companies; terciles by mean premium, cuts ${q1.toFixed(2)} / ${q2.toFixed(2)} $M)`);
P(`developed shares p_a, a = 1..5: ${[1, 2, 3, 4, 5].map((a) => pa(a).toFixed(3)).join(', ')}`);
P(`\nfits by the S191 moment method (deviance of y = v (U-m)^2/(1-a) over the scored rows; smaller is better):`);
for (const m of M) P(`  ${m.name.padEnd(80)} deviance ${dev(m.s2).toFixed(1)}`);
const wlist = (t) => CO.filter((co) => co.t === t).map((co) => sum(co.cells.map((c) => c.w)) / co.cells.length).sort((a, b) => a - b);
const medw = [0, 1, 2].map((t) => { const x = wlist(t); return x[Math.floor(x.length / 2)]; });
P(`\nbest weight of a year seen at p = 0.243 relative to a mature year's (same premium w), (A + B)/(A + B/p) where s2 = A + B/p: at the median mean premium of each tercile (${medw.map((x) => x.toFixed(1)).join(' / ')} $M)`);
for (const m of M.slice(1)) P(`  ${m.name.slice(0, 44).padEnd(46)} ${medw.map((w) => (m.s2({ w, wbar: w, p: 1, v: w }) / m.s2({ w, wbar: w, p: pa(1), v: w * pa(1) })).toFixed(3)).join(' / ')}   (p = 0.243 if no year part)`);
// ---- prices ----
function prices(model, label) {
  const s2 = model.s2, S = (c) => s2(c);
  const spec = (j, c) => c;
  const prec = (c) => 1 / S(c);
  const d = { X: CO.map((co) => Array.from({ length: TT }, (_, s) => { const c = co.cells.find((x) => x.s === s); return c ? c.U : 0; })), w: CO.map((co) => Array.from({ length: TT }, (_, s) => { const c = co.cells.find((x) => x.s === s); return c ? prec(c) : 0; })) };
  const fit = E.fitBS(d), t2 = fit.tau2;
  function scenario(keep, assumedPrec, scale = 1) {
    const rows = CO.map((co) => co.cells.filter((c) => keep(c.s)));
    const pi = rows.map((r) => sum(r.map(assumedPrec)));
    const trueVar = rows.map((r, i) => sum(r.map((c) => assumedPrec(c) ** 2 * S(c))) / pi[i] ** 2);
    const Kt = trueVar.map((v, i) => trueVar.map((_, k) => (i === k ? t2 + v : 0)));
    // the analyst's blend weights use the assumed variance of the company mean: 1/pi up to the scale (nu = 1 when weights are true precisions)
    // the analyst's variance of a company mean is scale/pi (weights are precisions of ITS noise law; scale 1 when that law is the true one)
    const av = pi.map((x) => scale / x);
    const Ka = av.map((v, i) => av.map((_, k) => (i === k ? t2 + v : 0)));
    const { b, z } = E.bestBlendWeights(Ka, t2);
    return CO.map((_, jj) => { const c = b.map((x, i) => (1 - z[jj]) * x + (i === jj ? z[jj] : 0)); return dot(c, mv(Kt, c)) - 2 * c[jj] * t2 + t2; });
  }
  const pw = CO.map((co) => sum(co.cells.map((c) => c.w)));
  const wavg = (e, ts) => { let n = 0, d_ = 0; e.forEach((x, i) => { if (ts.includes(CO[i].t)) { n += x * pw[i]; d_ += pw[i]; } }); return n / d_; };
  const best = prec, matureP = (c) => 1 / s2({ ...c, p: 1, v: c.w }), constNu = (c) => c.v, all = () => true;
  const base = scenario(all, best);
  P(`\n-- true model ${label}: tau^2 = ${t2.toFixed(4)}; best-rule error ${(wavg(base, [0, 1, 2]) / t2).toFixed(4)} tau^2 (terciles ${[0, 1, 2].map((t) => (wavg(base, [t]) / t2).toFixed(3)).join(' / ')})`);
  P('rule                                                       price % : all / small / middle / large tercile');
  const res = {};
  const rules = [];
  for (const m of [1, 2, 3, 5]) rules.push([`drop the latest ${m}`, scenario((s) => s <= TT - 1 - m, best)]);
  const nuHat = E.fitBS({ X: d.X, w: CO.map((co) => Array.from({ length: TT }, (_, s) => { const c = co.cells.find((x) => x.s === s); return c ? c.v : 0; })) }).sigma2;
  rules.push(['young years as mature', scenario(all, matureP)], [`constant-nu rule w p (nu-hat ${nuHat.toFixed(3)})`, scenario(all, constNu, nuHat)]);
  for (const [lab, e] of rules) { const pr = [[0, 1, 2], [0], [1], [2]].map((ts) => 100 * (wavg(e, ts) / wavg(base, ts) - 1)); res[lab] = pr;
    P(`  ${lab.padEnd(30)} ${pr.map((x) => x.toFixed(2).padStart(8)).join(' ')}`); }
  return res;
}
P('\n(check: M0 = S181 reproduces drop 1/2/3/5 = 2.27 / 8.15 / 17.92 / 51.22 %, as mature 14.85 % in the "all" column; the constant-nu rule is the best rule there)');
for (const m of M) prices(m, m.name);
fs.writeFileSync(path.join(__dirname, 'article3-yearprice.out.txt'), out.join('\n') + '\n');
