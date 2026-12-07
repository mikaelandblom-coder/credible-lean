// Tests for app/ultimates.js (PLAN-ultimates U5, app step): estimated ultimates as pricing data in the Regions world, and the
// level-target variant of Development.ultimateSE (notes/ultimates-pricing.md §5, Finding 89).
// Run: node --test app/ultimates.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const D = require('./development.js');
const E = require('./engine.js');
const U = require('./ultimates.js');
const { close, sum } = require('./test-util.js');

const world = (p) => E.makeWorld(Object.assign({ normal: true }, p || {}));
const quad = (C, x) => sum(C.map((row, i) => x[i] * sum(row.map((v, j) => v * x[j]))));

test('annualPattern: increasing, ends at 1, increments sum to 1', () => {
  const { P, y } = U.annualPattern(18, 8);
  for (let k = 1; k < 8; k++) assert.ok(P[k] > P[k - 1]);
  close(P[7], 1, 1e-12, 'end'); close(sum(y), 1, 1e-12, 'increments');
});

test('ultimateSE: the default target is unchanged, and the level target is another covariance (positive variances, symmetric, PSD)', () => {
  const w = world({ J: 1, T: 8, volume: 2000 }), d = U.drawTriangles(w, U.annualPattern(18, 8), E.rng(2)), tri = d.tris[0], wr = w.w[0];
  const a = D.ultimateSE(tri, wr), b = D.ultimateSE(tri, wr, 'ult'), c = D.ultimateSE(tri, wr, 'level');
  assert.deepEqual(a.cov, b.cov);
  assert.notDeepEqual(a.cov.cl, c.cov.cl);
  for (const M of ['cl', 'bf', 'gb']) {
    c.cov[M].forEach((row, i) => {
      assert.ok(row[i] > 0, 'variance');
      row.forEach((v, j) => close(v, c.cov[M][j][i], 1e-9, 'symmetric'));
    });
    const r = E.rng(9); for (let k = 0; k < 20; k++) assert.ok(quad(c.cov[M], c.cov[M].map(() => r.normal())) > -1e-9 * c.cov[M][0][0], 'PSD');
  }
});

test('the level-target delta covariance of the CL error matches the simulated error against the true level (diagonal within 25%)', () => {
  const w = world({ J: 1, T: 8, tau: 1e-4, volume: 2000 }), pat = U.annualPattern(18, 8), r = E.rng(5), n = 400, S = 7;
  const emp = new Array(S).fill(0), avg = new Array(S).fill(0);
  for (let i = 0; i < n; i++) {
    const d = U.drawTriangles(w, pat, r), R = D.ultimateSE(d.tris[0], w.w[0], 'level');
    R.est.rows.forEach((q, a) => { emp[a] += (q.cl / w.w[0][q.s] - d.levels[0]) ** 2 / n; avg[a] += R.cov.cl[a][a] / w.w[0][q.s] ** 2 / n; });
  }
  for (let a = 0; a < S; a++) assert.ok(Math.abs(avg[a] / emp[a] - 1) < 0.25, `year ${a + 1}: ${avg[a]} vs ${emp[a]}`);
});

test('estimatedData: the oldest year is exact, maturity rises with age, the pattern covariance is symmetric with a nonnegative diagonal', () => {
  const w = world({ J: 3, T: 8 }), d = U.drawTriangles(w, U.annualPattern(18, 8), E.rng(4)), est = U.estimatedData(w, d);
  for (let j = 0; j < 3; j++) {
    close(est.X[j][0], d.full[j][0], 1e-12, 'oldest year = fully developed ratio'); assert.equal(est.p[j][0], 1);
    assert.ok(est.p[j][6] < est.p[j][1] && est.p[j][1] < 1, 'younger years are less developed');
    est.Pat[j].forEach((row, a) => { assert.ok(row[a] >= 0); row.forEach((v, b) => close(v, est.Pat[j][b][a], 1e-9, 'symmetric')); });
  }
});

test('meanExtra: diagonal covariance v gives v · Σ aₜ² with aₜ the volume shares of the young years', () => {
  const wp = [5, 3, 2, 1], v = 0.04, Pat = [[v, 0, 0], [0, v, 0], [0, 0, v]], tot = sum(wp);
  close(U.meanExtra(wp, Pat), v * sum(wp.slice(1).map((x) => (x / tot) ** 2)), 1e-12, 'extra');
});

test('with no pattern covariance the estimated fit is Bühlmann–Straub on the volumes w·p̂ (and treats nothing else specially)', () => {
  const w = world({ J: 5, T: 8 }), d = U.drawTriangles(w, U.annualPattern(18, 8), E.rng(6)), est = U.estimatedData(w, d);
  est.Pat = est.Pat.map((C) => C.map((row) => row.map(() => 0)));
  const f = U.fitTreatments(w, d, est), bs = E.fitBS({ w: w.w.map((row, j) => row.map((v, t) => v * est.p[j][t])), X: est.X });
  f.estimated.rates.forEach((x, j) => close(x, bs.rates[j], 1e-9, `rate ${j}`));
});

test('everything developed (a very fast pattern): the three treatments agree', () => {
  const w = world({ J: 6, T: 8 }), c = U.one(w, { seed: 3, theta: 0.3 });
  c.f.ideal.rates.forEach((x, j) => { close(c.f.asExact.rates[j], x, 5e-3, 'as exact'); close(c.f.estimated.rates[j], x, 5e-3, 'estimated'); });
});

test('compare is reproducible from the seed; a slow pattern makes "as exact" cost much more than a fast one, and estimating it helps (S137 and Finding 89, as a check of the page, not a general result)', () => {
  const w = world(), a = U.compare(w, { n: 100, seed: 3, theta: 18 }), b = U.compare(w, { n: 100, seed: 3, theta: 18 });
  assert.deepEqual(a, b);
  const fast = U.compare(w, { n: 100, seed: 3, theta: 6 }), slow = U.compare(w, { n: 100, seed: 3, theta: 40 });
  assert.ok(fast.costExact < 0.05, `fast ${fast.costExact}`);
  assert.ok(slow.costExact > 0.25 && slow.costExact > 3 * fast.costExact, `slow ${slow.costExact}`);
  assert.ok(slow.costEstimated < slow.costExact, `estimated ${slow.costEstimated} < exact ${slow.costExact}`);
  assert.ok(slow.young > fast.young && slow.maturity < fast.maturity);
});
