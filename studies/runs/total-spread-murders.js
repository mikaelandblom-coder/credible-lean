// S257. Real data: does the stated error of a portfolio total from the spread of its yearly totals (Finding 204 (a)) match next year's miss better than the fit's own?
// Goal: notes/estimated-correlation.md, stage 5.
//
// PROTOCOL (written 2026-12-28, committed and pushed before any run on these data that computes a miss or a stated error).
//   DATA  US county murders 1980-1996 (studies/data/countymurders.csv; PyPI wooldridge, from Census and FBI UCR). No study in this repo has used it. Not insurance:
//     cohort = county, portfolio = state, volume = population / 10,000, ratio = murders per 10,000. States with at least 10 counties. All counties of a state in the file.
//     A state-window is left out (and counted) if the state has no murder at all in one of its years (taken to be non-reporting). Nothing else is left out.
//   WINDOWS  T training years, the next year is the target. PRIMARY T = 5, targets 1985 to 1996 (12, overlapping). SECONDARY T = 10, targets 1990 to 1996.
//   PREDICTOR  the same for every method: the total rate of the T years pooled (own experience's total, over all counties). The target is the state's rate next year.
//     miss = target - predictor. Only the stated variance v of the miss differs between methods. Volumes of the target year are taken as known.
//   METHODS
//     spread  v = S + s2. S = the formula of Finding 204 (a) with year shares W_t / W; s2 = sum (R_t - predictor)^2 / (T - 1) over the yearly state rates R_t (next year's own noise).
//     bs      v = sigma2 (1/W + 1/W_next), sigma2 of Buhlmann-Straub (BS/1): the fit's own, as in S255.
//     corr    v = V (1 + W/W_next), V = s' Sigma s: s the counties' volume shares, Sigma the noise table of the package's correlated fit (corrBS/3: its K less tau2 on the diagonal).
//   SCORES  PRIMARY: log v + miss^2 / v (lower is better; rewards a variance that is right on average), mean over state-windows, paired difference spread - bs.
//     Standard error clustered by state and clustered by target year; the LARGER one is used. A difference beyond 2 of it counts.
//     SECONDARY: the same for spread - corr; share of targets inside the 90 % interval (predictor +- q sqrt(v); q = the t quantile with T - 1 degrees of freedom for spread, 1.645 for bs and corr);
//     median of miss^2 / v (a right normal variance: 0.45; t with 4 degrees of freedom: 0.55); the share of state-windows with miss^2 > 4 v; the mean log score per target year.
//   AGAINST THE IDEA  (1) the primary difference is not below zero by 2 standard errors; (2) even if it is, the spread's 90 % interval holds less than 80 % of targets
//     (then it is better, but not an honest error here); (3) spread no better than corr: then the gain is from modelling correlation at all, not from the yearly totals.
//   EXPECTED, written before the run: the US murder rate rose to the early 1990s and fell after (general knowledge), so years are dependent and both assumptions fail. Guess: spread beats bs, both
//     intervals too narrow, spread's 90 % coverage under 80 %.
//   LIMITS known now: one data set, not insurance; the states share years, so there are about 2 to 3 independent windows of 5 years, and no standard error here covers a shared national swing.
//   ALREADY SEEN: the file's columns, that it has 2,197 counties in each of 17 years with no missing values or duplicate rows, and counties per state (38 states with 10 or more).
//     No value of murders or population, no rate, no miss, no stated error.
//   TESTED BEFORE THE COMMIT: `selftest` only (simulated data; checks that the three variances are finite and positive).
//   Anything looked at after the first result is post hoc.
// Run: python3 scripts/studies.py save total-spread-murders.js   (node studies/runs/total-spread-murders.js; `selftest`)
'use strict';
const L = require('./lib.js'), { E, sum, range } = L, SELF = process.argv.includes('selftest');
const BS = L.fit('BS/1'), CORR = L.fit('corrBS/3');
const Q = { 5: 2.132, 10: 1.833 };   // 0.95 quantiles of t with T - 1 degrees of freedom

// data = { X, w }: counties x (T + 1) years; the last year is the target
function window_(data) {
  const T = data.X[0].length - 1, tr = { X: data.X.map((r) => r.slice(0, T)), w: data.w.map((r) => r.slice(0, T)) };
  const Wt = range(T + 1).map((t) => sum(data.w.map((r) => r[t]))), Rt = range(T + 1).map((t) => sum(data.w.map((r, j) => r[t] * data.X[j][t])) / Wt[t]);
  if (Rt.some((r) => r === 0)) return null;
  const W = sum(Wt.slice(0, T)), a = Wt.slice(0, T).map((x) => x / W), p = sum(a.map((x, t) => x * Rt[t])), Wn = Wt[T];
  const d2 = range(T).map((t) => (Rt[t] - p) ** 2), S = sum(a.map((x, t) => x * x * d2[t] / (1 - 2 * x))) / (1 + sum(a.map((x) => x * x / (1 - 2 * x))));
  const bs = BS(tr), corr = CORR(tr), s = tr.w.map((r) => sum(r) / W);
  const V = sum(s.map((x, j) => x * sum(s.map((y, k) => y * (corr.K[j][k] - (j === k ? corr.tau2 : 0))))));
  const v = { spread: S + sum(d2) / (T - 1), bs: bs.sigma2 * (1 / W + 1 / Wn), corr: V * (1 + W / Wn) };
  for (const [k, x] of Object.entries(v)) if (!(x > 0 && Number.isFinite(x))) throw new Error(`${k}: stated variance ${x}`);
  return { m2: (Rt[T] - p) ** 2, v, T };
}

// standard error of a mean, clustered
function clusterSE(x, g) {
  const m = sum(x) / x.length, c = new Map();
  x.forEach((y, i) => c.set(g[i], (c.get(g[i]) || 0) + y - m));
  const G = c.size;
  return Math.sqrt(G / (G - 1) * sum([...c.values()].map((s) => s * s))) / x.length;
}

function report(rows, T) {
  const ids = ['spread', 'bs', 'corr'], n = rows.length, st = rows.map((r) => r.state), yr = rows.map((r) => r.year);
  const score = (r, k) => Math.log(r.v[k]) + r.m2 / r.v[k];
  console.log(`\nT = ${T}: ${n} state-windows, ${new Set(st).size} states, targets ${Math.min(...yr)} to ${Math.max(...yr)}`);
  console.log('method  log score (mean)  inside 90 %  median miss^2/v  miss^2 > 4v');
  for (const k of ids) {
    const z = rows.map((r) => r.m2 / r.v[k]), q = k === 'spread' ? Q[T] : 1.645;
    console.log(`${k.padEnd(7)} ${(sum(rows.map((r) => score(r, k))) / n).toFixed(3).padStart(10)}   ${(100 * z.filter((x) => x <= q * q).length / n).toFixed(1).padStart(12)} %  ${L.quantile(z, 0.5).toFixed(2).padStart(10)}  ${(100 * z.filter((x) => x > 4).length / n).toFixed(1).padStart(12)} %`);
  }
  for (const k of ['bs', 'corr']) {
    const d = rows.map((r) => score(r, 'spread') - score(r, k)), m = sum(d) / n, a = clusterSE(d, st), b = clusterSE(d, yr);
    console.log(`spread - ${k}: ${m.toFixed(3)}, SE by state ${a.toFixed(3)}, by target year ${b.toFixed(3)}; larger ${Math.max(a, b).toFixed(3)} (${Math.abs(m) > 2 * Math.max(a, b) ? (m < 0 ? 'spread better' : 'spread worse') : 'no difference seen'})`);
  }
  console.log('log score per target year (spread, bs, corr)');
  for (const y of [...new Set(yr)].sort((a, b) => a - b)) {
    const g = rows.filter((r) => r.year === y);
    console.log(`  ${y}: ${ids.map((k) => (sum(g.map((r) => score(r, k))) / g.length).toFixed(2)).join('  ')}   inside 90 %: ${ids.map((k) => (100 * g.filter((r) => r.m2 / r.v[k] <= (k === 'spread' ? Q[T] : 1.645) ** 2).length / g.length).toFixed(0)).join(' / ')}`);
  }
}

L.study({ S: 'S257', seed: 'none (no random numbers)' }, () => {
  if (SELF) {
    const world = E.makeWorld({ J: 20, T: 6, rho: 0.3 }), r = E.rng(1);
    for (let k = 0; k < 20; k++) window_(E.draw(world, r).data);
    console.log('selftest: 20 simulated windows, all stated variances finite and positive');
    return;
  }
  const byState = new Map();
  for (const r of L.csv('countymurders.csv')) {
    if (!byState.has(r.state)) byState.set(r.state, []);
    byState.get(r.state).push(r);
  }
  for (const T of [5, 10]) {
    const rows = []; let dropped = 0;
    for (const [state, list] of byState) {
      if (new Set(list.map((r) => r.county)).size < 10) continue;
      for (let year = 1980 + T; year <= 1996; year++) {
        const data = L.table(list.filter((r) => r.year >= year - T && r.year <= year), { unit: 'county', period: 'year', w: (r) => r.popul / 1e4, x: (r) => r.murders / (r.popul / 1e4) });
        const out = window_(data);
        if (out) rows.push({ ...out, state, year }); else dropped++;
      }
    }
    report(rows, T);
    console.log(`state-windows left out for a year without any murder: ${dropped}`);
  }
});
