// app/engine.js: Bühlmann–Straub with a year-centred noise variance, BSy/1 (Finding 143). Run: node --test app/bs-year.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const E = require('./engine.js');
const { close, sum } = require('./test-util.js');

const r = E.rng(143), g = () => Math.sqrt(-2 * Math.log(1 - r())) * Math.cos(2 * Math.PI * r());
const range = (n) => Array.from({ length: n }, (_, i) => i);
const fit = E.FITS['BSy/1'];

/** Volumes vⱼuₜ, levels with spread 1, noise sd 3 per unit volume. */
function proportional(J, T) {
  const v = range(J).map(() => r() * 5 + 0.2), u = range(T).map(() => r() + 0.2);
  return { u, data: { w: v.map((a) => u.map((b) => a * b)), X: v.map((a) => { const level = 10 + g(); return u.map((b) => level + 3 * g() / Math.sqrt(a * b)); }) } };
}
/** Unequal volume patterns; with probability `hole` a cell is empty (never a cohort's first two years). */
const ragged = (J, T, hole) => {
  const w = range(J).map(() => range(T).map((t) => (t > 1 && r() < hole ? 0 : r() * 9 + 0.1)));
  return { w, X: w.map((row) => { const level = 10 + 2 * g(); return row.map((x) => (x > 0 ? level + 3 * g() / Math.sqrt(x) : 0)); }) };
};
const addYear = (d, e) => ({ w: d.w, X: d.X.map((row, j) => row.map((x, t) => (d.w[j][t] > 0 ? x + e[t] : 0))) });

test('volumes in proportion: σ̂², τ̂², z and the differences between rates do not move under any year effect', () => {
  for (let k = 0; k < 200; k++) {
    const J = 2 + Math.floor(r() * 7), T = 2 + Math.floor(r() * 6), { u, data } = proportional(J, T), e = range(T).map(() => 20 * g());
    const a = fit(data), b = fit(addYear(data, e)), shift = sum(u.map((x, t) => x * e[t])) / sum(u);
    close(a.sigma2, b.sigma2, 1e-8, 'sigma2');
    close(a.tau2, b.tau2, 1e-7, 'tau2');
    a.z.forEach((z, j) => close(z, b.z[j], 1e-7, 'z'));
    a.rates.forEach((x, j) => close(x + shift, b.rates[j], 1e-8, 'rate moves by the common average effect only'));
    assert.ok(a.flags.proportional && a.notes.length === 1, 'no note on proportion');
    assert.equal(a.df, (J - 1) * (T - 1));
  }
});

test('volumes in proportion: σ̂² is the formula of Finding 143 (the prototype notes/year_effect_immune.js) and τ̂² that of eq. (39)', () => {
  for (let k = 0; k < 100; k++) {
    const J = 2 + Math.floor(r() * 6), T = 3 + Math.floor(r() * 4), { data } = proportional(J, T), f = fit(data);
    const { X, w } = data, wj = w.map(sum), m = X.map((row, j) => sum(row.map((x, t) => w[j][t] * x)) / wj[j]);
    const xbar = range(T).map((t) => sum(range(J).map((j) => w[j][t] * (X[j][t] - m[j]))) / sum(range(J).map((j) => w[j][t])));
    const yc = sum(range(J).map((j) => sum(range(T).map((t) => w[j][t] * (X[j][t] - m[j] - xbar[t]) ** 2)))) / ((J - 1) * (T - 1));
    close(f.sigma2, yc, 1e-9, 'sigma2');
    const s = E.sigmaHat(data);
    close(f.tauRaw, E.thesisTau(s.m, s.wt, s.Sig).tau2, 1e-9, 'tau2 of eq. (39)');
  }
});

test('any volumes and empty cells: σ̂² does not see a year effect; the notes say that immunity is not proved', () => {
  for (let k = 0; k < 200; k++) {
    const J = 2 + Math.floor(r() * 7), T = 3 + Math.floor(r() * 5), data = ragged(J, T, k % 2 ? 0.4 : 0), e = range(T).map(() => 20 * g());
    const a = fit(data), b = fit(addYear(data, e));
    close(a.sigma2, b.sigma2, 1e-7, 'sigma2');
    assert.ok(a.rates.every(Number.isFinite) && a.sigma2 > 0, 'finite');
    assert.ok(!a.flags.proportional && a.notes.some((n) => /not proved harmless/.test(n)), 'note');
  }
  // and the rates do move: immunity really fails without proportion
  const d = { w: [[9, 1], [1, 9], [5, 5]], X: [[1, 2], [3, 3.5], [6, 8]] };
  const diff = (f) => f.means[0] - f.means[1];
  assert.ok(Math.abs(diff(fit(d)) - diff(fit(addYear(d, [0, 10])))) > 1);
});

test('the two-way residual is the least-squares one on any volumes: the same as alternating cohort and year means', () => {
  for (let k = 0; k < 50; k++) {
    const d = ragged(2 + Math.floor(r() * 6), 3 + Math.floor(r() * 4), k % 2 ? 0.3 : 0), e = d.X[0].map(() => 0), a = d.X.map(() => 0);
    const mean = (x, w) => (sum(w) > 0 ? sum(x.map((v, i) => w[i] * v)) / sum(w) : 0);
    for (let it = 0; it < 3000; it++) {
      d.X.forEach((row, j) => { a[j] = mean(row.map((x, t) => x - e[t]), d.w[j]); });
      e.forEach((_, t) => { e[t] = mean(d.X.map((row, j) => row[t] - a[j]), d.w.map((w) => w[t])); });
    }
    const rss = sum(d.X.map((row, j) => sum(row.map((x, t) => d.w[j][t] * (x - a[j] - e[t]) ** 2))));
    close(E.twoWayResidual(d).rss, rss, 1e-7, 'rss');
  }
});

test('plain BS gives up under a large year effect; BSy does not', () => {
  const { data } = proportional(8, 5), shocked = addYear(data, [0, 40, -30, 10, 5]);
  assert.equal(E.FITS['BS/1'](shocked).tau2, 0);
  close(fit(shocked).tau2, fit(data).tau2, 1e-7, 'tau2');
});

test('edge cases: a clear error or finite rates', () => {
  assert.throws(() => fit({ w: [[1, 1, 1]], X: [[1, 2, 3]] }), /only one region/);
  assert.throws(() => fit({ w: [[1], [2]], X: [[1], [2]] }), /two observed years/);
  // no year shared by two cohorts that have two: no degree of freedom
  assert.throws(() => fit({ w: [[1, 1, 0], [0, 0, 1]], X: [[1, 2, 0], [0, 0, 3]] }), /degree of freedom/);
  // two groups without a common year: fits, and says so
  const two = { w: [[1, 1, 0, 0], [2, 1, 0, 0], [0, 0, 1, 2], [0, 0, 1, 1]], X: [[1, 2, 0, 0], [3, 3, 0, 0], [0, 0, 4, 5], [0, 0, 6, 8]] };
  const f = fit(two);
  assert.ok(f.rates.every(Number.isFinite) && f.df === 2 && f.warnings.some((x) => /no year in common/.test(x)), JSON.stringify(f.warnings));
  // an empty year and a cohort without any year (onObserved): as if they were not there
  const d = { w: [[1, 0, 2], [2, 0, 1], [0, 0, 0]], X: [[1, 0, 3], [2, 0, 5], [0, 0, 0]] };
  const g0 = fit(d), g1 = fit({ w: [[1, 2], [2, 1]], X: [[1, 3], [2, 5]] });
  g1.rates.forEach((x, j) => close(g0.rates[j], x, 1e-12, 'rate'));
  assert.ok(Number.isFinite(g0.rates[2]));
  // a year with one cohort only adds nothing to σ̂²
  const one = { w: [[1, 1, 1], [1, 1, 0]], X: [[1, 2, 9], [3, 2, 0]] };
  close(fit(one).sigma2, fit({ w: [[1, 1], [1, 1]], X: [[1, 2], [3, 2]] }).sigma2, 1e-12, 'sigma2');
});

test('BS/1 and the default fit are not touched', () => {
  const { data } = proportional(5, 4), f = E.FITS['BS/1'](data);
  close(f.sigma2, E.fitBS(data).sigma2, 1e-15, 'BS');
  assert.equal(f.notes, undefined);
});
