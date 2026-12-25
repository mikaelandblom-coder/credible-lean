// app/engine.js: the opt-in gain report and the switch that keeps the total (Findings 173, 178, 179, 181). Run: node --test app/gain-shown.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const E = require('./engine.js');
const { close, sum } = require('./test-util.js');

const normal = (u) => Math.sqrt(-2 * Math.log(1 - u())) * Math.cos(2 * Math.PI * u());
/** J cohorts, T years; volume per year v(j), times g(t); σ² = 1; levels with standard deviation sd. */
function world(J, T, seed, { v = () => 1, g = () => 1, sd = 0.45, shock = 0 } = {}) {
  const u = E.rng(seed), mu = Array.from({ length: J }, () => 10 + sd * normal(u)), z = Array.from({ length: T }, () => shock * normal(u));
  const w = mu.map((_, j) => z.map((_, t) => v(j, J) * g(t)));
  return { mu, data: { w, X: mu.map((l, j) => z.map((s, t) => l + s + normal(u) / Math.sqrt(w[j][t]))) } };
}
const loss = (d, mu, r) => sum(d.w.map((w, j) => sum(w) * (r[j] - mu[j]) ** 2));

test('gainShown agrees with notes/gain_chosen.py: 1000 equal cohorts say yes, 300 are silent for the whole method', () => {
  const big = E.gainShown(world(1000, 5, 1).data), small = E.gainShown(world(300, 5, 1).data);
  assert.ok(big.procedure.yes && big.atK.yes);   // no order between the two limits: the second takes its best k, the first the k used
  assert.ok(!small.procedure.yes && /silent/.test(small.procedure.why));
  close(big.D, 1, 1e-12, 'D at equal volumes');
  assert.ok(big.sigma2Low < 1 && big.sigma2Low > 0.8, `lower limit for σ²: ${big.sigma2Low}`);
});

test('unequal years or volumes above five to one: the fixed-k line still speaks, the other says why not', () => {
  const a = E.gainShown(world(3000, 5, 2, { g: (t) => 1 + t / 4 }).data);
  assert.ok(!a.procedure.available && /equal volume/.test(a.procedure.why) && a.atK.yes);
  const b = E.gainShown(world(400, 5, 3, { v: (j, J) => 100 ** (j / (J - 1)) }).data);
  assert.ok(!b.procedure.available && /five to one/.test(b.procedure.why));
  const w = Array.from({ length: 400 }, (_, j) => 100 ** (j / 399));   // the condition hD of vol_gain_shown_all, by brute force
  let sumD = 0; for (let n = 0; n < 4000; n++) sumD += (n + 1) * Math.max(...w.map((x) => (1 / x) ** 2 * (1 - 1 / x) ** n));
  assert.ok(b.D >= sumD && b.D < 1.1 * sumD, `D = ${b.D} against ${sumD}`);
  const c = E.gainShown(world(400, 5, 3, { v: (j, J) => 5 ** (j / (J - 1)) }).data);
  assert.ok(c.procedure.available && c.D <= 2.5, `D at five to one: ${c.D} (Lean: 5/2)`);
});

test('no gain to show: cohorts so far apart that pooling hurts at the k given; k = 0; the limit stays below the true mean gain', () => {
  const far = world(1000, 5, 4, { sd: 20 });
  assert.ok(!E.gainShown(far.data, { k: 5 }).atK.yes);
  assert.equal(E.gainShown(far.data, { k: 0 }).atK.yes, false);
  let over = 0;
  for (let s = 0; s < 60; s++) {
    const { data, mu } = world(400, 5, 100 + s), k = 5, r = E.gainShown(data, { k }), c = k / (k + 5), a = sum(mu) / 400;
    const gain = 400 * (2 * c - c * c) * (1 - 1 / 400) - sum(mu.map((x) => 5 * c * c * (x - a) ** 2));
    if (r.atK.limit > gain) over++;
  }
  assert.ok(over <= 3, `limit above the true gain in ${over} of 60`);
});

test('missing years are skipped, bad options fail loudly', () => {
  const { data } = world(500, 4, 5);
  data.w[0][1] = 0; data.X[0][1] = 0; data.w[1] = [3, 0, 0, 0];
  const r = E.gainShown(data);
  assert.ok(Number.isFinite(r.atK.limit) && !r.procedure.available && r.text.length === 3);
  assert.throws(() => E.gainShown(data, { error: 0 }));
  assert.throws(() => E.gainShown(data, { k: -1 }));
});

test('keepTotal keeps the total and is off by default; the default follows a common shift by itself', () => {
  const { data, mu } = world(20, 5, 6, { v: (j) => 1 + j, shock: 0.3 }), f = E.FITS['corrBS/3'](data), g = E.keepTotal(f, data);
  const { wt, m } = E.cohortMeans(data), tot = (r) => sum(wt.map((x, j) => x * r[j]));
  close(tot(g.rates), tot(m), 1e-8, 'total');
  close(g.rates[3] - f.rates[3], g.rates[9] - f.rates[9], 1e-10, 'one constant');
  assert.ok(!f.balanced);
  const up = { w: data.w, X: data.X.map((x) => x.map((y) => y + 7)) }, f7 = E.FITS['corrBS/3'](up);
  f.rates.forEach((r, j) => close(f7.rates[j], r + 7, 1e-8, 'shift'));
  assert.ok(Number.isFinite(loss(data, mu, g.rates)));
});
