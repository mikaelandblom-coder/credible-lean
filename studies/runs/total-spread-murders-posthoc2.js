// S257, POST HOC 2: the `sceptic`'s attacks on the first reading, written into a script of our own after both earlier outputs were seen. None was planned.
//   (1) is the gain over bs correlation, or only that the correlated fit has a noise variance per county? Two stated errors without correlation: `diag`, its table without the covariances; `own`, raw county variances;
//   (2) coverage spread against corr with the same t quantile; (3) mean miss^2 / v (right = 1); (4) without the two states that carry most of the difference; the median difference;
//   (5) what the file holds: a few large counties by code, and county-years with no murder in a county that averages 10 or more.
// Run: node studies/runs/total-spread-murders-posthoc2.js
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
  // no correlation: (a) the correlated fit's noise table without its covariances; (b) each county's own noise variance, raw
  const Vdiag = sum(s.map((x, j) => x * x * (corr.K[j][j] - corr.tau2)));
  const Vown = sum(tr.X.map((r, j) => { const wj = sum(tr.w[j]), m = sum(r.map((x, t) => tr.w[j][t] * x)) / wj; return s[j] * s[j] * sum(r.map((x, t) => tr.w[j][t] * (x - m) ** 2)) / (T - 1) / wj; }));
  const v = { diag: Vdiag * (1 + W / Wn), own: Vown * (1 + W / Wn), spread: S + sum(d2) / (T - 1), bs: bs.sigma2 * (1 / W + 1 / Wn), corr: V * (1 + W / Wn) };
  for (const [k, x] of Object.entries(v)) if (!(x > 0 && Number.isFinite(x))) throw new Error(`${k}: stated variance ${x}`);
  return { m2: (Rt[T] - p) ** 2, v, T, rho: corr.rho };
}

// standard error of a mean, clustered
function clusterSE(x, g) {
  const m = sum(x) / x.length, c = new Map();
  x.forEach((y, i) => c.set(g[i], (c.get(g[i]) || 0) + y - m));
  const G = c.size;
  return Math.sqrt(G / (G - 1) * sum([...c.values()].map((s) => s * s))) / x.length;
}


const ids = ['spread', 'bs', 'corr', 'diag', 'own'], score = (r, k) => Math.log(r.v[k]) + r.m2 / r.v[k], f = (x) => x.toFixed(2);
const se2 = (d, rows) => Math.max(clusterSE(d, rows.map((r) => r.state)), clusterSE(d, rows.map((r) => r.year)));
const diff = (rows, a, b) => { const d = rows.map((r) => score(r, a) - score(r, b)); return `${f(sum(d) / d.length)} (SE ${f(se2(d, rows))})`; };

L.study({ S: 'S257', seed: 'none (no random numbers)' }, () => {
  const byState = new Map(), all = L.csv('countymurders.csv');
  for (const r of all) { if (!byState.has(r.state)) byState.set(r.state, []); byState.get(r.state).push(r); }
  const byCounty = new Map();
  for (const r of all) { if (!byCounty.has(r.county)) byCounty.set(r.county, []); byCounty.get(r.county).push(r.murders); }
  console.log(`counties in the file: ${byCounty.size}; of 17031 (Cook), 4013 (Maricopa), 12086 and 12025 (Miami-Dade): ${[17031, 4013, 12086, 12025].filter((c) => byCounty.has(c)).join(' ') || 'none'}`);
  console.log(`county-years with no murder in a county averaging 10 or more a year: ${sum([...byCounty.values()].map((m) => (sum(m) / m.length >= 10 ? m.filter((x) => x === 0).length : 0)))}`);
  for (const T of [5, 10]) {
    const rows = [];
    for (const [state, list] of byState) {
      if (new Set(list.map((r) => r.county)).size < 10) continue;
      for (let year = 1980 + T; year <= 1996; year++) {
        const data = L.table(list.filter((r) => r.year >= year - T && r.year <= year), { unit: 'county', period: 'year', w: (r) => r.popul / 1e4, x: (r) => r.murders / (r.popul / 1e4) });
        const out = window_(data);
        if (out) rows.push({ ...out, state, year });
      }
    }
    console.log(`\nT = ${T} (n ${rows.length})`);
    console.log(`  rho of the correlated fit: median ${L.quantile(rows.map((r) => r.rho), 0.5).toFixed(3)}, zero in ${(100 * rows.filter((r) => !(r.rho > 0)).length / rows.length).toFixed(0)} %`);
    for (const k of ['corr', 'diag', 'own']) console.log(`  score ${k} - bs: ${diff(rows, k, 'bs')}`);
    for (const k of ['corr', 'diag', 'own']) console.log(`  score spread - ${k}: ${diff(rows, 'spread', k)}`);
    console.log(`  mean miss^2/v (right = 1): ${ids.map((k) => `${k} ${f(sum(rows.map((r) => r.m2 / r.v[k])) / rows.length)}`).join(', ')}`);
    const c = rows.map((r) => 100 * ((r.m2 / r.v.spread <= Q[T] ** 2) - (r.m2 / r.v.corr <= Q[T] ** 2)));
    console.log(`  inside 90 %, same t quantile, spread - corr: ${(sum(c) / c.length).toFixed(1)} points (SE ${se2(c, rows).toFixed(1)})`);
    const tot = new Map();
    for (const r of rows) tot.set(r.state, (tot.get(r.state) || 0) + score(r, 'spread') - score(r, 'bs'));
    const top = [...tot].sort((a, b) => a[1] - b[1]).slice(0, 2), all_ = sum([...tot.values()]), rest = rows.filter((r) => !top.some(([s]) => s === r.state));
    console.log(`  states carrying most of spread - bs: ${top.map(([s, x]) => `FIPS ${s} ${(100 * x / all_).toFixed(0)} %`).join(', ')}; without them ${diff(rest, 'spread', 'bs')}; median difference ${f(L.quantile(rows.map((r) => score(r, 'spread') - score(r, 'bs')), 0.5))}; spread better in ${[...tot.values()].filter((x) => x < 0).length} of ${tot.size} states`);
  }
});
