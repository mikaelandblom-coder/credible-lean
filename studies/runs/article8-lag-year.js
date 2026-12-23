// S217: is the low noise of the youngest chain-ladder ultimates (S183, S191: 0.19 at lag 1 against 0.44 over all years) a matter of lag 1, or of
// accident year 1997? For article 8 ("What is not settled") and Finding 123.
//
// PROTOCOL, written and committed before the first run (2026-12-23).
//   Why: at the single cutoff 1997 every lag-1 row is accident year 1997, and every mature row (lags 7-10) is 1988-91. So S191's ratio 0.25 (largest third)
//     compares two sets of accident years as well as two lags, and its company bootstrap cannot see that. Finding 123 reads it as lag alone.
//   Data: CAS workers' compensation paid, the whole 10 x 10 square (cas-wkcomp-lags.csv has all lags to 10 for every accident year), so each accident year
//     is seen at lag 1 and at lag 10. S191's 83 companies, premium floor, thirds by mean premium, and link ratios (cutoff 1997 triangle, no hindsight).
//   Seen before writing it: S181-S196 (all at cutoff 1997), among them a common accident-year effect that runs from +0.12 (1990) to -0.11 (1995). Nothing
//     seen by accident year at lag 1 except 1997.
//   Statistic: U = ultimate of (company j, year t) seen at lag a (paid loss ratio x F_a; a = 10 is the outcome itself), m = premium-weighted mean of the lag-10
//     ratios of the company's OTHER years (the same m for every lag of a year; at least 2 other years), y(j,t,a) = w p_a (U - m)^2. Its mean over a set of companies: Y_t(a).
//   PRIMARY, exact factorization of S191's kind of ratio, for all companies and for the largest third:
//     R = Y_97(1) / Y_88-91(10)  =  LAG x YEAR,  LAG = Y_97(1)/Y_97(10) (same companies, same year),  YEAR = Y_97(10)/Y_88-91(10) (same lag).
//     Intervals: company bootstrap (B = 2000). For LAG also its value in each of the ten accident years, and the ratio of the ten-year means.
//   Reading fixed now: Finding 123's reading (year part carried whole) predicts LAG near p_1 = 0.24 in the largest third in most accident years and YEAR near 1.
//     Against it: ten-year LAG in the largest third above 0.6, or 1997's LAG outside the range of the other nine. "Accident year matters too": YEAR below 0.6 or above 1.67.
//   SECONDARY: (a) the direct split at lag 1: A = mean of w (R_10 - m)^2 and the projection error w p (U_1 - R_10)^2, with the cross term; (b) everything repeated after taking out
//     the common accident-year effect (the premium-weighted mean over companies of U - m at that year and lag); (c) link ratios of the whole square instead.
//   Not a test of a model: ten accident years, one line, one triangle.
// Run: node studies/runs/article8-lag-year.js [B] (default 2000; output article8-lag-year.out.txt).
'use strict';
const fs = require('fs'), path = require('path');
const sum = (x) => x.reduce((a, b) => a + b, 0), mean = (x) => sum(x) / x.length;
const out = []; const P = (s = '') => { out.push(s); console.log(s); };
const B = +process.argv[2] || 2000, TT = 10, T0 = 1988, FLOOR = 0.1;
const rows = fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8').split('\n').filter((l) => /^\d/.test(l)).map((l) => l.split(',').map(Number));
const ids = [...new Set(rows.map((r) => r[0]))], ix = new Map(ids.map((g, j) => [g, j]));
// X[j][t][a], W[j][t]: loss ratio and premium ($M); same floor and sign rule per cell as S191
const X = ids.map(() => Array.from({ length: TT }, () => Array(TT + 1).fill(NaN))), W = ids.map(() => Array(TT).fill(0));
for (const [g, ay, lag, pr, , paid] of rows) if (pr / 1000 >= FLOOR && paid >= 0) { X[ix.get(g)][ay - T0][lag] = paid / pr; W[ix.get(g)][ay - T0] = pr / 1000; }
const ok = (j, t, a) => W[j][t] > 0 && Number.isFinite(X[j][t][a]);
function links(full) { const F = Array(TT + 2).fill(1), f = Array(TT + 1).fill(1);
  for (let b = 1; b < TT; b++) { let n = 0, d = 0; ids.forEach((_, j) => { for (let t = 0; t < TT; t++) if ((full || t + b <= TT - 1) && ok(j, t, b) && ok(j, t, b + 1)) { n += W[j][t] * X[j][t][b + 1]; d += W[j][t] * X[j][t][b]; } }); f[b] = n / d; }
  for (let a = TT - 1; a >= 1; a--) F[a] = F[a + 1] * f[a]; return F; }
// S191's companies and thirds: at least 3 of the years 1988-92 seen on the 1997 diagonal; thirds of mean diagonal premium
const diag = (j) => [...Array(TT).keys()].filter((t) => ok(j, t, TT - t));
const comp = [...Array(ids.length).keys()].filter((j) => diag(j).filter((t) => t < 5).length >= 3), mp = (j) => mean(diag(j).map((t) => W[j][t]));
const srt = comp.map(mp).sort((a, b) => a - b), q1 = srt[Math.floor(srt.length / 3)], q2 = srt[Math.floor(2 * srt.length / 3)], third = (j) => (mp(j) < q1 ? 0 : mp(j) < q2 ? 1 : 2);
function build(F, demean) { // cells: y per company, year, lag; NaN if missing
  const D = comp.map((j) => Array.from({ length: TT }, (_, t) => { const o = [...Array(TT).keys()].filter((s) => s !== t && ok(j, s, TT)); if (o.length < 2 || !ok(j, t, TT)) return null;
    const m = sum(o.map((s) => W[j][s] * X[j][s][TT])) / sum(o.map((s) => W[j][s])); return Array.from({ length: TT + 1 }, (_, a) => (a && ok(j, t, a) ? X[j][t][a] * F[a] - m : NaN)); }));
  if (demean) for (let t = 0; t < TT; t++) for (let a = 1; a <= TT; a++) { let n = 0, d = 0; comp.forEach((j, i) => { if (D[i][t] && Number.isFinite(D[i][t][a])) { n += W[j][t] * D[i][t][a]; d += W[j][t]; } }); comp.forEach((j, i) => { if (D[i][t]) D[i][t][a] -= n / d; }); }
  return D; }
const yv = (D, F, i, t, a) => (D[i][t] && Number.isFinite(D[i][t][a]) && Number.isFinite(D[i][t][1]) ? W[comp[i]][t] / F[a] * D[i][t][a] ** 2 : NaN);
const Y = (D, F, list, ts, a) => { const v = []; for (const i of list) for (const t of ts) { const y = yv(D, F, i, t, a); if (Number.isFinite(y)) v.push(y); } return mean(v); };
const all = comp.map((_, i) => i), big = all.filter((i) => third(comp[i]) === 2), mid = all.filter((i) => third(comp[i]) === 1), small = all.filter((i) => third(comp[i]) === 0), ten = [...Array(TT).keys()];
function rng(a) { return () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
const pct = (v, p) => { const s = [...v].sort((a, b) => a - b); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; }, f4 = (x) => x.toFixed(4);
P(`S217: lag 1 or accident year 1997? CAS paid workers' compensation, whole square, ${comp.length} companies (thirds ${small.length} / ${mid.length} / ${big.length}, cuts ${q1.toFixed(2)} / ${q2.toFixed(2)} $M)`);
for (const [name, full, dem] of [['PRIMARY: link ratios of the 1997 triangle', false, false], ['(b) common accident-year effect taken out', false, true], ['(c) link ratios of the whole square', true, false]]) {
  const F = links(full), D = build(F, dem); P(`\n== ${name};  p_1 = ${f4(1 / F[1])}`);
  for (const [lab, L] of [['all', all], ['largest third', big], ['middle third', mid], ['smallest third', small]]) {
    const st = (list) => { const l1 = Y(D, F, list, [9], 1), l10 = Y(D, F, list, [9], 10), old = Y(D, F, list, [0, 1, 2, 3], 10); return [l1 / old, l1 / l10, l10 / old, Y(D, F, list, ten, 1) / Y(D, F, list, ten, 10)]; };
    const s = st(L), r = rng(20261224), bs = Array.from({ length: B }, () => st(L.map(() => L[Math.floor(r() * L.length)])));
    P(`  ${lab}: ` + ['R = Y97(1)/Y88-91(10)', 'LAG (1997)', 'YEAR (1997 / 1988-91)', 'LAG, ten years'].map((n, k) => `${n} ${f4(s[k])} [${f4(pct(bs.map((b) => b[k]), 0.025))}, ${f4(pct(bs.map((b) => b[k]), 0.975))}]`).join(';  '));
    if (lab !== 'middle third' && lab !== 'smallest third') { P(`    LAG by accident year 1988..97: ${ten.map((t) => (Y(D, F, L, [t], 1) / Y(D, F, L, [t], 10)).toFixed(3)).join(' ')}`);
      P(`    Y(10) by accident year:        ${ten.map((t) => Y(D, F, L, [t], 10).toFixed(3)).join(' ')}`); P(`    Y(1) by accident year:         ${ten.map((t) => Y(D, F, L, [t], 1).toFixed(3)).join(' ')}`); }
    const g = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map((a) => (Y(D, F, L, ten, a) / Y(D, F, L, ten, 10)).toFixed(3)); P(`    ten-year Y(a)/Y(10), a = 1..10: ${g.join(' ')}`);
    let a1 = 0, pe = 0, cr = 0, n = 0; for (const i of L) for (const t of ten) if (Number.isFinite(yv(D, F, i, t, 1)) && Number.isFinite(yv(D, F, i, t, 10))) { const d = D[i][t][10], e = D[i][t][1] - d, w = W[comp[i]][t], p = 1 / F[1]; a1 += w * p * d * d; pe += w * p * e * e; cr += 2 * w * p * d * e; n++; }
    P(`    lag-1 noise split (mean of w p x): outcome's own deviation ${f4(a1 / n)}, projection error ${f4(pe / n)}, cross term ${f4(cr / n)}, sum ${f4((a1 + pe + cr) / n)} (${n} cells)`);
  }
}
fs.writeFileSync(path.join(__dirname, 'article8-lag-year.out.txt'), out.join('\n') + '\n');
