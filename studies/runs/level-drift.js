// S238: do the levels of real cohorts move away from the average, towards it, or neither, from the years a tariff is made on to the year it is for?
//
// STATUS: protocol committed before the first run on real data. Without the argument `real` only simulated tables are used; that is what was run before the commit.
//
// PROTOCOL (2026-12-25)
//   Question (Finding 187): a gain of credibility for the average level of the past reaches next year's tariff only if levels do not move away from the average. The extra error of credibility is
//     2 sum w_j c_j (y_j - ybar)(mu_j,past - mu_j,next), positive if cohorts end up FURTHER from the average than their past was (the drift of random walks included), negative if they come closer.
//   Measure: lambda = sum_j w_j (dist_j,past)(level_j,next - level_j,past) / sum_j w_j (dist_j,past)^2, levels relative to the year's average. Without noise bias: the past years of each origin are split into two halves A and B
//     (every other year); one half gives the distance, the other the past level, and they are swapped and averaged:  num = w (zA - 1)(zN - zB), den = w (zA - 1)(zB - 1), summed over cohorts, both orders and origins.
//     The claims noise of different years is taken as independent. z = the half's volume-weighted ratio (after a year index: each year over its basket average, basket = the cohort's smallest year volume),
//     divided by its average with the fixed weights w = the cohort's volume over all years. lambda = +0.1: 10 % further from the average; -0.1: 10 % closer.
//   Data: the ten tables of S237 (studies/data), same units and years, nothing dropped or capped beyond units without volume in some year. ALL were used before: S237 printed for them a ratio of distant to neighbouring years'
//     differences (4.62 in wk, 1.71 in ca, near 1 elsewhere), which says that levels move, not in which direction; its held-out errors are related to this measure (credibility did worse in some). So this is a new question on used data.
//     eu has 3 years: one origin. Tables of the same source (n and l, province and cell) are not independent evidence.
//   Origins: every year from the third on; each origin counts by its own num and den. PRIMARY: lambda per table, all origins pooled, 95 % interval from 2000 resamples of cohorts (seed 238). The interval does not cover other years.
//     Verdict per table: "away" if the interval lies above 0, "towards" if below, else "not told". If den is not positive (or negative in more than 2.5 % of the resamples) the table is "no spread to measure".
//   Secondary: lambda with the last year alone; with all origins but the largest cohort left out (one cohort can carry a volume-weighted sum).
//   Bonferroni: ten intervals; a verdict that does not hold at 99.5 % is marked with a question mark.
//   WHAT COUNTS AGAINST US: "away" in half of the told tables or more. Then gains for the average level (Findings 173, 179) are the wrong target in such data. All "not told" is a result too: the data cannot settle it.
//   Self-test (simulated, claims counts, 200 cohorts, 8 years): no drift, every cohort 5 % a year further out, random walk 5 % a year, return to a fixed level. Expected sign: 0, +, + (weak: the past halves overlap), -.
//     Seen before the commit (two draws each): about 0, +13 and +12 (told), 0 and +1, -5 and -2: a walk of 5 % and a return of 15 % are too weak to be told apart from no drift in a table of this size.
// Run: node studies/runs/level-drift.js real      (without `real`: the self-test only)
'use strict';
const L = require('./lib.js');
const { sum, range, dot, wmean } = L, P = console.log, REAL = process.argv.slice(2).includes('real'), B = 2000;

const full = (d, key) => { const ok = range(d.w.length).filter((j) => d.w[j].every((w) => w > 0)); return { key, X: ok.map((j) => d.X[j]), w: ok.map((j) => d.w[j]), dropped: d.w.length - ok.length }; };
function realSets() {
  const tab = (key, file, o, keep) => full(L.table(L.csv(file).filter(keep || (() => true)), o), key);
  const cas = (key, file) => tab(key, file, { unit: 'GRCODE', period: 'AY', w: (r) => Math.max(0, r.PREM), x: (r) => (r.PREM > 0 ? r.INCUR / r.PREM : 0) });
  const out = [tab('wc', 'workerscomp.csv', { unit: 'CL', period: 'YR', w: (r) => r.PR / 1e6, x: (r) => (r.PR > 0 ? r.LOSS / r.PR : 0) }), cas('ca', 'cas-comauto.csv'), cas('ol', 'cas-othliab.csv'), cas('wk', 'cas-wkcomp.csv')];
  for (const [key, def] of [['euP', 'province'], ['euC', 'prov_gender_fuel']]) for (const [m, y] of [['n', 'N'], ['l', 'L']]) out.push(tab(key + '-' + m, 'eumtpl-cells.csv', { unit: 'cohort', period: 'year', w: (r) => r.W, x: (r) => r[y] / r.W }, (r) => r.def === def && r.type === 'all'));
  for (const [m, y] of [['n', 'claims'], ['l', 'paid_usd']]) out.push(tab('fl-' + m, 'nfip/florida-county-year.csv', { unit: 'fips', period: 'year', w: (r) => r.policy_years, x: (r) => r[y] / r.policy_years }));
  return out;
}
function world(kind, seed) {
  const r = L.E.rng(seed), J = 200, T = 8, X = [], w = [];
  for (let j = 0; j < J; j++) {
    const W = 40 * Math.exp(1.6 * r()), m = 0.25 * r.normal(); let s = 0; const row = [], v = [];
    for (let t = 0; t < T; t++) {
      if (kind === 'walk') s += 0.05 * r.normal(); if (kind === 'return') s = t ? 0.5 * s + 0.15 * Math.sqrt(0.75) * r.normal() : 0.15 * r.normal();
      const l = Math.max(0.05, 1 + (kind === 'away' ? m * (1 + 0.05 * t) : m) + s), u = W * (0.7 + 0.6 * r()); let n = 0, p = Math.exp(-u * l), c = p; const z = r(); while (z > c && n < 2000) { n++; p *= u * l / n; c += p; }
      v.push(u); row.push(n / u);
    }
    X.push(row); w.push(v);
  }
  return full({ X, w }, kind);
}

/** num and den per cohort and origin. */
function parts(d) {
  const T = d.X[0].length, q = d.w.map((r) => Math.min(...r)), W = d.w.map(sum), tot = sum(W), f = range(T).map((t) => wmean(d.X.map((r) => r[t]), q)), Z = d.X.map((r) => r.map((x, t) => x / f[t])), out = [];
  if (f.some((x) => !(x > 0))) throw new Error('year without claims');
  const half = (ts) => { const z = Z.map((r, j) => wmean(ts.map((t) => r[t]), ts.map((t) => d.w[j][t]))), a = wmean(z, W); return z.map((x) => x / a); };
  for (let t = 2; t < T; t++) {
    const a = half(range(t).filter((s) => s % 2 === 0)), b = half(range(t).filter((s) => s % 2 === 1)), n = half([t]);
    out.push({ num: W.map((w, j) => w / tot * ((a[j] - 1) * (n[j] - b[j]) + (b[j] - 1) * (n[j] - a[j])) / 2), den: W.map((w, j) => w / tot * (a[j] - 1) * (b[j] - 1)) });
  }
  return { out, W };
}
function lambda(os, seed, js0) {
  const J = os[0].num.length, js = js0 || range(J), n = js.map((j) => sum(os.map((o) => o.num[j]))), d = js.map((j) => sum(os.map((o) => o.den[j])));
  const bs = L.bootstrap(range(js.length), B, seed, (ii) => [sum(ii.map((i) => n[i])), sum(ii.map((i) => d[i]))]), neg = bs.filter((x) => !(x[1] > 0)).length / B, v = bs.map((x) => x[0] / x[1]).sort((a, b) => a - b), at = (p) => v[Math.min(B - 1, Math.max(0, Math.round(p * (B - 1))))];
  return { v: sum(n) / sum(d), lo: at(0.025), hi: at(0.975), lo2: at(0.0025), hi2: at(0.9975), neg, spread: sum(d) / os.length };
}
function verdict(r) {
  if (!(r.spread > 0) || r.neg > 0.025) return 'no spread to measure';
  return r.lo > 0 ? 'away' + (r.lo2 > 0 ? '' : ' ?') : r.hi < 0 ? 'towards' + (r.hi2 < 0 ? '' : ' ?') : 'not told';
}
const pc = (x) => (100 * x).toFixed(0).padStart(5), show = (r) => `${pc(r.v)} [${pc(r.lo)},${pc(r.hi)}]`;
function line(d) {
  const { out, W } = parts(d), all = lambda(out, 238), last = lambda(out.slice(-1), 238), big = W.indexOf(Math.max(...W)), less = lambda(out, 238, range(W.length).filter((j) => j !== big));
  P(`${d.key.padEnd(8)}${String(W.length).padStart(5)}${String(d.dropped).padStart(8)}${String(d.X[0].length).padStart(6)}${(100 * Math.sqrt(Math.max(0, all.spread))).toFixed(0).padStart(8)}   ${show(all)}   ${verdict(all).padEnd(21)}${show(last)}   ${show(less)}`);
}
P('lambda in per cent: + further from the average than the past was, - closer; 95 % interval over cohorts');
P('table    units dropped years  spread   all origins           verdict              last year only        without the largest cohort');
if (REAL) realSets().forEach(line); else for (const [k, s] of [['none', 1], ['away', 2], ['walk', 3], ['return', 4], ['none', 5], ['away', 6], ['walk', 7], ['return', 8]]) line(world(k, s));
