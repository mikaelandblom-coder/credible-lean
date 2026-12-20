// S183: bootstrap of S181's by-seen-lag noise check (article3-realdata.js, immature()) over companies, and the a = 1 estimate split by company size.
// Run: node studies/runs/article3-bootstrap.js [B] (default 2000; output article3-bootstrap.out.txt). Same data, floor, filter, link ratios,
// fit (E.fitBS on the chain-ladder ultimates, volume w p) and statistic as immature(5, 'paid'); only the set of companies is resampled.
//   A: the 83 selected companies resampled with replacement, link ratios F kept at the original (pooled over all 132 companies).
//   B: the full pipeline: all 132 companies resampled, link ratios re-estimated from the resample, then the >= 3-valid-years filter.
// Statistic per seen-lag group: nu_hat = mean of v (U - m_j)^2 / (1 - a) over rows with a = v/v_j* < 0.9, m_j and v_j* from the sample's own
// cohort means (as in S181). Illustrative: the resampling spread of a statistic, not a test of the model.
'use strict';
const E = require('../../app/engine.js');
const fs = require('fs'), path = require('path');
const sum = (x) => x.reduce((a, b) => a + b, 0);
const out = []; const P = (s = '') => { out.push(s); console.log(s); };
const B = +process.argv[2] || 2000;
const rowsAll = fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('GR')).map((l) => l.split(',').map(Number));
const cos = [...new Set(rowsAll.map((r) => r[0]))], cidx = new Map(cos.map((g, j) => [g, j])), JJ = cos.length, TT = 10, T0 = 1988, FLOOR = 0.1, COL = 5;
const Xl = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0))), Wl = Array.from({ length: TT + 1 }, () => cos.map(() => Array(TT).fill(0)));
for (const r of rowsAll) { const [g, ay, lag, pr] = r, inc = r[COL]; if (pr / 1000 >= FLOOR && inc >= 0) { const j = cidx.get(g); Wl[lag][j][ay - T0] = pr / 1000; Xl[lag][j][ay - T0] = inc / pr; } }
const lagOf = (s) => TT - s;
function linkF(list) { // pooled link ratios over the (possibly repeated) companies in list; F_a = prod_{b>=a} f_b
  const fl = Array(TT + 1).fill(1), F = Array(TT + 2).fill(1);
  for (let b = 1; b <= 9; b++) { let n = 0, d = 0;
    for (const j of list) for (let s = 0; s <= TT - 1 - b; s++) if (Wl[b][j][s] > 0 && Wl[b + 1][j][s] > 0) { n += Wl[b][j][s] * Xl[b + 1][j][s]; d += Wl[b][j][s] * Xl[b][j][s]; }
    fl[b] = n / d; }
  for (let a = 9; a >= 1; a--) F[a] = F[a + 1] * fl[a];
  return F;
}
const eligible = (j) => [0, 1, 2, 3, 4].filter((s) => Wl[lagOf(s)][j][s] > 0).length >= 3;
const meanPrem = (j) => { const v = []; for (let s = 0; s < TT; s++) if (Wl[lagOf(s)][j][s] > 0) v.push(Wl[lagOf(s)][j][s]); return sum(v) / v.length; };
const bucket = (a) => (a === 1 ? 'a=1' : a <= 3 ? 'a=2-3' : a <= 6 ? 'a=4-6' : 'a=7-10');
const KEYS = ['a=1', 'a=2-3', 'a=4-6', 'a=7-10'];
const F0 = linkF([...Array(JJ).keys()]), ids0 = [...Array(JJ).keys()].filter(eligible);
const size0 = ids0.map(meanPrem), med0 = [...size0].sort((a, b) => a - b)[Math.floor(size0.length / 2)];
const t1 = [...size0].sort((a, b) => a - b), q1 = t1[Math.floor(t1.length / 3)], q2 = t1[Math.floor(2 * t1.length / 3)];
// statistic on a list of companies (indices into cos, repeats allowed) with link ratios F
function stat(list, F, splitAt) {
  const pa = (a) => 1 / F[a];
  const U = (j, s) => (Wl[lagOf(s)][j][s] > 0 ? Xl[lagOf(s)][j][s] * F[lagOf(s)] : null);
  const d = { X: list.map((j) => [...Array(TT).keys()].map((s) => U(j, s) ?? 0)), w: list.map((j) => [...Array(TT).keys()].map((s) => (U(j, s) === null ? 0 : Wl[lagOf(s)][j][s] * pa(lagOf(s))))) };
  const fit = E.fitBS(d), m = E.cohortMeans(d).m, vstar = d.w.map(sum);
  const acc = {}; KEYS.forEach((k) => (acc[k] = [0, 0]));
  const sb = {}; const sz = { small: [0, 0], large: [0, 0], t1: [0, 0], t2: [0, 0], t3: [0, 0] };
  list.forEach((j, i) => { for (let s = 0; s < TT; s++) if (d.w[i][s] > 0) {
    const v = d.w[i][s], a = v / vstar[i]; if (a >= 0.9) continue;
    const y = v * (d.X[i][s] - m[i]) ** 2 / (1 - a), k = bucket(lagOf(s)); acc[k][0] += y; acc[k][1]++;
    { const z = meanPrem(j), h = z < q1 ? 't1' : z < q2 ? 't2' : 't3', key = h + ' ' + k; sb[key] = sb[key] || [0, 0]; sb[key][0] += y; sb[key][1]++; }
    if (lagOf(s) === 1) { const z = meanPrem(j), g = z < splitAt ? 'small' : 'large', h = z < q1 ? 't1' : z < q2 ? 't2' : 't3';
      sz[g][0] += y; sz[g][1]++; sz[h][0] += y; sz[h][1]++; } } });
  const est = {}; KEYS.forEach((k) => (est[k] = acc[k][0] / acc[k][1])); const ns = {}; KEYS.forEach((k) => (ns[k] = acc[k][1]));
  const es = {}, nsz = {}; for (const g in sz) { es[g] = sz[g][0] / sz[g][1]; nsz[g] = sz[g][1]; }
  return { sb, nu: fit.sigma2, est, ns, es, nsz, nco: list.length };
}
// seeded generator
function mulberry32(a) { return () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
const rnd = mulberry32(20261220);
const pick = (arr) => Array.from({ length: arr.length }, () => arr[Math.floor(rnd() * arr.length)]);
const pct = (a, p) => { const x = [...a].filter(Number.isFinite).sort((u, v) => u - v); return x[Math.min(x.length - 1, Math.floor(p * x.length))]; };
const f3 = (x) => x.toFixed(3);

P(`S183: bootstrap over companies of the by-seen-lag noise check (S181), B = ${B}, seed 20261220`);
const p0 = stat(ids0, F0, med0);
P(`\npoint estimate (as S181): ${ids0.length} companies, fitted nu = ${p0.nu.toFixed(4)}`);
P('  ' + KEYS.map((k) => `${k}: ${f3(p0.est[k])} (n=${p0.ns[k]})`).join('   '));
P(`a = 1 by company size (mean premium per valid year, $M; median ${med0.toFixed(2)}, tercile cuts ${q1.toFixed(2)} / ${q2.toFixed(2)}):`);
P('  halves: small ' + f3(p0.es.small) + ` (n=${p0.nsz.small}), large ` + f3(p0.es.large) + ` (n=${p0.nsz.large}); terciles: ` + ['t1', 't2', 't3'].map((g) => `${f3(p0.es[g])} (n=${p0.nsz[g]})`).join(' / '));

P('point estimate of nu_hat by size tercile (rows) and seen-lag group (columns), n in brackets (is the low value specific to a = 1, or to small companies?):');
for (const h of ['t1', 't2', 't3']) P('  ' + h + ': ' + KEYS.map((k) => { const v = p0.sb[h + ' ' + k]; return `${k} ${f3(v[0] / v[1])} (${v[1]})`; }).join('   '));
function run(label, gen) {
  const R = [];
  for (let b = 0; b < B; b++) R.push(gen());
  P(`\n== ${label} ==`);
  P('statistic                 mean    2.5%    50%   97.5%   | share of replicates with it >= the replicate\'s own fitted nu | >= original 0.4375');
  const col = (fn) => R.map(fn);
  const show = (name, v, nuv) => {
    const ok = v.filter(Number.isFinite), m = sum(ok) / ok.length;
    const geOwn = nuv ? ok.filter((x, i) => x >= nuv[i]).length / ok.length : NaN, geOrig = ok.filter((x) => x >= p0.nu).length / ok.length;
    P(`${name.padEnd(22)} ${f3(m).padStart(7)} ${f3(pct(ok, 0.025)).padStart(7)} ${f3(pct(ok, 0.5)).padStart(6)} ${f3(pct(ok, 0.975)).padStart(7)}   |  ${Number.isFinite(geOwn) ? geOwn.toFixed(3) : '   -'}  |  ${geOrig.toFixed(3)}`);
  };
  show('fitted nu', col((r) => r.nu), null);
  for (const k of KEYS) show(`nu_hat ${k}`, col((r) => r.est[k]), col((r) => r.nu));
  show('ratio a=1 / fitted', col((r) => r.est['a=1'] / r.nu), null);
  show('size small, a=1', col((r) => r.es.small), col((r) => r.nu));
  show('size large, a=1', col((r) => r.es.large), col((r) => r.nu));
  show('tercile 1, a=1', col((r) => r.es.t1), col((r) => r.nu)); show('tercile 2, a=1', col((r) => r.es.t2), col((r) => r.nu)); show('tercile 3, a=1', col((r) => r.es.t3), col((r) => r.nu));
  show('large - small, a=1', col((r) => r.es.large - r.es.small), null);
  const dd = col((r) => r.est['a=1'] - r.est['a=2-3']); show('a=1 minus a=2-3', dd, null);
  const mn = R.map((r) => Math.min(...KEYS.slice(1).map((k) => r.est[k]))); show('min over a>=2 groups', mn, null);
  P(`share of replicates with nu_hat(a=1) below every other group: ${(R.filter((r) => KEYS.slice(1).every((k) => r.est['a=1'] < r.est[k])).length / R.length).toFixed(3)}`);
  P(`share with nu_hat(a=1) <= 0.185 (point estimate): ${(R.filter((r) => r.est['a=1'] <= p0.est['a=1']).length / R.length).toFixed(3)}  (bootstrap is centred near the estimate, so ~0.5 is expected; the interval above is the spread)`);
}
run('A: the 83 companies resampled, link ratios fixed', () => stat(pick(ids0), F0, med0));
run('B: all 132 resampled, link ratios re-estimated, filter applied', () => { const l = pick([...Array(JJ).keys()]); return stat(l.filter(eligible), linkF(l), med0); });
fs.writeFileSync(path.join(__dirname, 'article3-bootstrap.out.txt'), out.join('\n') + '\n');
