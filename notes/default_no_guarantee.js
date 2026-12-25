// Finding 186: the loss of the package's default when one small cohort is far from many large ones (computed; an illustration, not a study).
//   node notes/default_no_guarantee.js      about 15 s
// J cohorts, five years, one cohort of volume 1, the others M; unit: own experience's mean error = 1.
// Table 1: standardized noise with variance 1, normal or gamma with skewness 4; the small cohort's level is the worst of seven, chosen on draws that are not used for the figures.
// Table 2: compound Poisson claims, sizes gamma with CV^2 = 3; the small cohort expects n claims in five years at the others' level, its own level is x times theirs.
// `budget`: the default with all adjustments scaled back so that their weighted square is at most the sum of the cohorts' own noise estimates (Finding 170). +- 2 standard errors.
'use strict';
const E = require('../app/engine.js'), T = 5, sum = (a) => a.reduce((x, y) => x + y, 0), loss = (w, a, b) => sum(w.map((v, j) => v * (a[j] - b[j]) ** 2));
function one(d, mu) {
  const w = d.w.map(sum), y = d.X.map((x, j) => sum(x.map((v, t) => v * d.w[j][t])) / w[j]), s = sum(d.X.map((x, j) => sum(x.map((v, t) => d.w[j][t] * (v - y[j]) ** 2)) / (T - 1)));
  const f = E.FITS['corrBS/3'](d), G = loss(w, f.rates, y), g = G > 0 ? Math.min(1, Math.sqrt(s / G)) : 1;
  return { own: loss(w, y, mu), def: loss(w, f.rates, mu), bud: loss(w, y.map((v, j) => v + g * (f.rates[j] - v)), mu), rate: f.rates[0] };
}
const show = (a, V) => { const m = sum(a) / a.length; return `${(m / V).toFixed(2)} +-${(2 * Math.sqrt(sum(a.map((x) => (x - m) ** 2))) / a.length / V).toFixed(2)}`.padEnd(18); };
const noise = { normal: (r) => r.normal(), 'gamma, skew 4': (r) => (r.gamma(0.25) - 0.25) / 0.5 };
console.log('1. noise           J      M   level, own s.e.   default           with budget       median rate of the small cohort');
for (const law of Object.keys(noise)) for (const J of [3, 10]) for (const M of [10, 100, 1e4, 1e6]) {
  const w = [1, ...Array(J - 1).fill(M)], run = (n, seed, D) => {
    const r = E.rng(seed), mu = w.map((_, j) => (j ? 0 : D));
    return Array.from({ length: n }, () => one({ w: w.map((v) => Array(T).fill(v / T)), X: w.map((v, j) => Array.from({ length: T }, () => mu[j] + noise[law](r) / Math.sqrt(v / T))) }, mu));
  };
  let best = null; for (const c of [0.03, 0.1, 0.2, 0.4, 0.8, 1.5, 3]) { const D = Math.sqrt(c * J) * M ** (1 / 3), v = sum(run(100, 186, D).map((o) => o.def)); if (!best || v > best.v) best = { v, D }; }
  const o = run(400, 1186, best.D);
  console.log(law.padEnd(15), String(J).padStart(4), String(M).padStart(7), best.D.toFixed(1).padStart(12), '     ', show(o.map((x) => x.def), J), show(o.map((x) => x.bud), J), o.map((x) => x.rate).sort((a, b) => a - b)[200].toFixed(1));
}
console.log('2. claims   J      M   n   level x   default           with budget');
for (const M of [10, 100]) for (const n of [100, 500]) for (const x of [1, 1.5, 2, 3]) {
  const J = 10, w = [n, ...Array(J - 1).fill(n * M)], mu = w.map((_, j) => (j ? 1 : x)), r = E.rng(2186);
  const cell = (l) => { const N = r.poisson(l); return N ? r.gamma(N / 3) * 3 : 0; };
  const o = Array.from({ length: 400 }, () => one({ w: w.map((v) => Array(T).fill(v / T)), X: w.map((v, j) => Array.from({ length: T }, () => cell(mu[j] * v / T) / (v / T))) }, mu)), V = 4 * sum(mu);
  console.log('        ', String(J).padStart(4), String(M).padStart(6), String(n).padStart(4), String(x).padStart(6), '    ', show(o.map((q) => q.def), V), show(o.map((q) => q.bud), V));
}
