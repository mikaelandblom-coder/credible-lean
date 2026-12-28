// app/engine.js: the opt-in error of the portfolio total from the spread of its yearly totals (Finding 204 (a)). Run: node --test app/total-spread.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const E = require('./engine.js');
const { close, sum, proved } = require('./test-util.js');

/** Constant shares: w[j][t] = s[j] * years[t]. */
const table = (s, years, x) => ({ w: s.map((v) => years.map((u) => v * u)), X: s.map((_, j) => years.map((_, t) => x(j, t))) });
const bs = (d) => E.totalSpread(E.fitBS(d), d);

test('totalSpread: unequal years, the formula of Finding 204 (a) computed directly', () => {
  const s = [1, 2, 7], years = [3, 4, 2, 5], X = [[1.2, 0.8, 1.5, 0.9], [0.5, 0.7, 0.4, 1.1], [1, 1.3, 0.9, 1.1]];
  const d = table(s, years, (j, t) => X[j][t]), r = bs(d);
  const a = years.map((u) => u / sum(years)), R = years.map((_, t) => sum(s.map((v, j) => v * X[j][t])) / sum(s));
  const mean = sum(R.map((x, t) => a[t] * x));
  const num = sum(R.map((x, t) => a[t] ** 2 * (x - mean) ** 2 / (1 - 2 * a[t]))), den = 1 + sum(a.map((x) => x ** 2 / (1 - 2 * x)));
  close(r.variance, num / den, 1e-12, 'variance');
  close(r.se ** 2, r.variance, 1e-12, 'se');
  close(r.total, mean, 1e-12, 'total');
  assert.equal(r.years, 4);
  assert.deepEqual(r.outside, []);
  const text = r.text.join(' ');
  for (const re of [/from the spread of 4 yearly totals/, /not the error of next year/, /no interval with a kept probability/, /too small when years move together/, /S257/, /too large with a trend/]) assert.match(text, re);
});

test('totalSpread: equal years give s²/T, two years included', () => {
  for (const T of [2, 3, 6]) {
    const d = table([2, 3], new Array(T).fill(5), (j, t) => 1 + 0.3 * j + 0.2 * ((t * t + j) % 4));
    const R = d.X[0].map((_, t) => (2 * d.X[0][t] + 3 * d.X[1][t]) / 5), mean = sum(R) / T;
    close(bs(d).variance, sum(R.map((x) => (x - mean) ** 2)) / (T - 1) / T, 1e-12, `T = ${T}`);
  }
});

test('totalSpread: right on average, correlated cohorts and unequal years (seeded simulation)', () => {
  const rand = E.rng(20261228), gauss = () => Math.sqrt(-2 * Math.log(1 - rand())) * Math.cos(2 * Math.PI * rand());
  const s = [1, 2, 3, 4], years = [4, 2, 3, 1, 2], theta = [0.8, 1, 1.1, 1.3], load = [0.5, 0.3, 0.2, 0.4], N = 40000;
  const truth = sum(s.map((v, j) => v * theta[j])) / sum(s), diff = [], stated = [], miss = [];
  for (let i = 0; i < N; i++) {
    // one shock a year, shared by all cohorts, and own noise whose variance falls with the volume
    const shock = years.map(gauss), d = table(s, years, (j, t) => theta[j] + load[j] * shock[t] + gauss() / Math.sqrt(s[j] * years[t]));
    const r = E.totalSpread(E.keepTotal(E.fitOwn(d), d), d);
    stated.push(r.variance); miss.push((r.total - truth) ** 2); diff.push(r.variance - (r.total - truth) ** 2);
  }
  // the exact value: Σ aₜ² Var Rₜ
  const a = years.map((u) => u / sum(years)), share = s.map((v) => v / sum(s));
  const V = sum(years.map((u, t) => a[t] ** 2 * (sum(share.map((x, j) => x * load[j])) ** 2 + sum(share.map((x, j) => x * x / (s[j] * u))))));
  const meanSE = (x) => { const m = sum(x) / N; return [m, Math.sqrt(sum(x.map((v) => (v - m) ** 2)) / (N - 1) / N)]; };
  for (const [label, x, want] of [['stated − exact', stated, V], ['squared miss − exact', miss, V], ['stated − squared miss (paired)', diff, 0]]) {
    const [m, se] = meanSE(x);
    assert.ok(Math.abs(m - want) <= 3 * se, `${label}: ${m - want} vs 3 SE ${3 * se}`);
    assert.ok(se < 0.01 * V, `${label}: too noisy to tell, SE ${se / V} of V`);
  }
});

test('totalSpread: a fit whose total is not own experience’s gets no number; E.keepTotal does', () => {
  const d = table([1, 4, 5], [1, 1, 1, 1], (j, t) => 1 + j + 0.1 * ((t + j) % 3));
  const fit = E.fitBS(d), off = Object.assign({}, fit, { rates: fit.rates.map((x) => x + 0.01) }), r = E.totalSpread(off, d);
  assert.equal(r.variance, null);
  assert.equal(r.se, null);
  assert.match(r.text.join(' '), /No error stated: .*not own experience’s.*E\.keepTotal/);
  close(E.totalSpread(E.keepTotal(off, d), d).variance, E.totalSpread(fit, d).variance, 1e-12, 'kept');
  assert.throws(() => E.totalSpread({ rates: [1, 2] }, d), /different numbers of cohorts/);
});

test('totalSpread: half the volume in one year, two unequal years and one year give no number', () => {
  const x = (j, t) => 1 + j + 0.2 * t * (j + 1);
  for (const [years, why] of [[[5, 2, 3], /one year has 50% of all volume/], [[8, 1, 1], /one year has 80%/], [[2, 3], /two years of unequal volume/], [[4], /one year of data/]]) {
    const d = table([1, 2], years, x), r = E.totalSpread(E.keepTotal(E.fitOwn(d), d), d);
    assert.equal(r.variance, null, `${years}`);
    assert.equal(r.text.length, 1);
    assert.match(r.text[0], why);
  }
});

test('totalSpread: changed shares and a missing cohort give a number marked outside the proof; an empty year is left out', () => {
  const d = table([1, 1, 2], [1, 1, 1, 1], (j, t) => 1 + j + 0.1 * ((t + 2 * j) % 3));
  d.w[0][1] = 2;
  let r = E.totalSpread(E.keepTotal(E.fitBS(d), d), d);
  assert.ok(r.variance > 0);
  assert.equal(r.outside.length, 1);
  assert.match(r.outside[0], /Outside the proof: cohorts’ shares .* too large on average/);
  assert.ok(r.text.includes(r.outside[0]));
  assert.ok(!r.text.some((x) => x.startsWith('Its square is right on average')), 'no unconditional claim beside it');
  d.w[0][1] = 0; d.X[0][1] = 0;
  r = E.totalSpread(E.keepTotal(E.fitBS(d), d), d);
  assert.ok(r.variance > 0);
  assert.match(r.outside[0], /1 cohort\(s\) are missing in some years/);
  const gap = { w: [[1, 0, 1, 1], [2, 0, 2, 2]], X: [[1, 0, 2, 3], [2, 0, 1, 2]] };
  assert.equal(bs(gap).years, 3);
  const flat = table([1, 2], [1, 1, 1], (j) => 1 + j);
  assert.match(bs(flat).outside[0], /all equal/);
});

test('totalSpread: the theorems it cites are proved', () => {
  for (const x of ['integral_spreadError_shifted', 'integral_sampleVar_div', 'spreadError_equal']) assert.ok(proved().has(`Credibility.TotalSpread.${x}`), x);
});
