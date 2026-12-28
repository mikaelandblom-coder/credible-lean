// S257, POST HOC: written after the protocol run's output was seen (total-spread-murders.out.txt). Three attempts to break it; none was planned.
//   (1) paired difference in 90 % coverage, spread against bs and corr, clustered SE (the protocol gave coverage without one);
//   (2) without state-windows where a yearly state rate is under half or over twice the window's median (looks like reporting gaps; this also drops real swings);
//   (3) small against large states (training-window murders below / above the median of the state-windows);
//   (4) coverage with the SAME quantile for all three (the protocol gave spread the wider t quantile and the fits 1.645).
// Run: node studies/runs/total-spread-murders-posthoc.js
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


const ids = ['spread', 'bs', 'corr'], Qk = (k, T) => (k === 'spread' ? Q[T] : 1.645), score = (r, k) => Math.log(r.v[k]) + r.m2 / r.v[k], covers = (r, k, T) => (r.m2 / r.v[k] <= Qk(k, T) ** 2 ? 1 : 0);
const se2 = (d, rows) => Math.max(clusterSE(d, rows.map((r) => r.state)), clusterSE(d, rows.map((r) => r.year)));
function line(label, rows, T) {
  const n = rows.length, f = (x) => x.toFixed(2);
  const part = ['bs', 'corr'].map((k) => {
    const d = rows.map((r) => score(r, 'spread') - score(r, k)), c = rows.map((r) => 100 * (covers(r, 'spread', T) - covers(r, k, T)));
    return `vs ${k}: score ${f(sum(d) / n)} (SE ${f(se2(d, rows))}), coverage ${(sum(c) / n).toFixed(1)} points (SE ${se2(c, rows).toFixed(1)}), spread better in ${(100 * d.filter((x) => x < 0).length / n).toFixed(0)} %`;
  });
  console.log(`  ${label} (n ${n}): inside 90 % ${ids.map((k) => (100 * sum(rows.map((r) => covers(r, k, T))) / n).toFixed(1)).join(' / ')}\n    ${part.join('\n    ')}`);
}

L.study({ S: 'S257', seed: 'none (no random numbers)' }, () => {
  const byState = new Map();
  for (const r of L.csv('countymurders.csv')) { if (!byState.has(r.state)) byState.set(r.state, []); byState.get(r.state).push(r); }
  for (const T of [5, 10]) {
    const rows = [];
    for (const [state, list] of byState) {
      if (new Set(list.map((r) => r.county)).size < 10) continue;
      for (let year = 1980 + T; year <= 1996; year++) {
        const cells = list.filter((r) => r.year >= year - T && r.year <= year);
        const data = L.table(cells, { unit: 'county', period: 'year', w: (r) => r.popul / 1e4, x: (r) => r.murders / (r.popul / 1e4) });
        const out = window_(data);
        if (!out) continue;
        const rate = range(T + 1).map((t) => sum(data.w.map((w, j) => w[t] * data.X[j][t])) / sum(data.w.map((w) => w[t]))), med = L.quantile(rate, 0.5);
        rows.push({ ...out, state, year, jump: rate.some((x) => x < med / 2 || x > 2 * med), size: sum(cells.filter((r) => r.year < year).map((r) => r.murders)) / T });
      }
    }
    const med = L.quantile(rows.map((r) => r.size), 0.5);
    console.log(`\nT = ${T} (coverage order: spread / bs / corr; median murders a year ${med.toFixed(0)})`);
    for (const [name, q] of [['1.645 for all', 1.645], ['t quantile for all', Q[T]]]) console.log(`  inside, ${name}: ${ids.map((k) => (100 * rows.filter((r) => r.m2 / r.v[k] <= q * q).length / rows.length).toFixed(1)).join(' / ')}`);
    line('all', rows, T);
    line('without jumps', rows.filter((r) => !r.jump), T);
    line('only jumps', rows.filter((r) => r.jump), T);
    line('small states', rows.filter((r) => r.size < med), T);
    line('large states', rows.filter((r) => r.size >= med), T);
  }
});
