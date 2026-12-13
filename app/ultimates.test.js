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

// ---------------------------------------------------------------------------------------------- smoothing the series (S162, "Smoothed ultimates" card)
test('drawTriangles: drift 0 keeps the old random stream and the level path is the constant level; drift > 0 moves the path', () => {
  const w = world({ J: 4, T: 8 }), pat = U.annualPattern(18, 8), d = U.drawTriangles(w, pat, E.rng(7));
  close(sum(d.full.flat()), 32.35205619428252, 1e-9, 'checksum of the stream before the drift option existed');
  d.path.forEach((row, j) => row.forEach((v) => assert.equal(v, d.levels[j])));
  const e = U.drawTriangles(w, pat, E.rng(7), { drift: 0.05 });
  assert.ok(e.path[0].some((v) => v !== e.levels[0]));
});

test('smoothSeries: weights sum to 1, q = 0 is the GLS mean, and a tiny noise returns the readings', () => {
  const T = 6, R = Array.from({ length: T }, (_, i) => Array.from({ length: T }, (_, j) => (i === j ? 0.01 * (i + 1) : 0.002))), y = [1.1, 0.9, 1.3, 1.0, 0.8, 1.2];
  const g = U.smoothSeries(y, R, 0), Ri = y.map((_, i) => E.solve(R, y.map((_, j) => (i === j ? 1 : 0)))), one = E.solve(R, y.map(() => 1)), gls = sum(one.map((x, i) => x * y[i])) / sum(one);
  g.W.forEach((d) => close(sum(d), 1, 1e-9, 'unbiased')); g.est.forEach((v) => close(v, gls, 1e-9, 'GLS mean')); assert.ok(Ri.length === T);
  const h = U.smoothSeries(y, R.map((row, i) => row.map((v, j) => (i === j ? 1e-9 : 0))), 0.1);
  h.est.forEach((v, k) => close(v, y[k], 1e-4, 'noise-free readings'));
});

test('smoothSeries: its standard error matches the simulated error (random-walk level, heteroscedastic noise, correlated pattern error)', () => {
  const T = 8, q = 0.003, r = E.rng(21), n = 6000, sd = [0.02, 0.03, 0.04, 0.06, 0.08, 0.12, 0.2, 0.3];
  const R = sd.map((a, i) => sd.map((b, j) => (i === j ? a * a : 0.2 * a * b * (i > 0 && j > 0 ? 1 : 0))));
  // draw the noise as a common factor (the shared pattern error) plus independent parts so that its covariance is R
  const load = sd.map((a, i) => (i > 0 ? Math.sqrt(0.2) * a : 0)), ind = sd.map((a, i) => Math.sqrt(Math.max(a * a - load[i] * load[i], 0)));
  const emp = new Array(T).fill(0); let se = null;
  for (let it = 0; it < n; it++) {
    const L = []; let m = 1.0; for (let t = 0; t < T; t++) { m += Math.sqrt(q) * r.normal(); L.push(m); }
    const f = r.normal(), y = L.map((l, t) => l + load[t] * f + ind[t] * r.normal()), s = U.smoothSeries(y, R, q);
    s.est.forEach((v, t) => { emp[t] += (v - L[t]) ** 2 / n; }); se = s.se;
  }
  se.forEach((v, t) => assert.ok(Math.abs(v * v / emp[t] - 1) < 0.15, `year ${t}: ${v * v} vs ${emp[t]}`));
});

test('estimateDrift: recovers the step variance and the noise scale from simulated series (pooled over regions)', () => {
  const T = 10, J = 12, q = 0.0025, c = 1.5, r = E.rng(33), sd = Array.from({ length: T }, (_, t) => 0.04 * (1 + 0.3 * t));
  const R = sd.map((a, i) => sd.map((b, j) => (i === j ? a * a : 0)));
  let qs = 0, cs = 0, q0 = 0; const reps = 60;
  for (let it = 0; it < reps; it++) {
    const series = [], null0 = [];
    for (let j = 0; j < J; j++) {
      const L = []; let m = 1; for (let t = 0; t < T; t++) { m += Math.sqrt(q) * r.normal(); L.push(m); }
      series.push({ y: L.map((l, t) => l + Math.sqrt(c) * sd[t] * r.normal()), R });
      null0.push({ y: L.map((l, t) => 1 + Math.sqrt(c) * sd[t] * r.normal()), R });
    }
    const e = U.estimateDrift(series); qs += e.q / reps; cs += e.c / reps; q0 += U.estimateDrift(null0).q / reps;
  }
  assert.ok(Math.abs(qs / q - 1) < 0.25, `q̂ ${qs} vs ${q}`); assert.ok(Math.abs(cs / c - 1) < 0.2, `ĉ ${cs} vs ${c}`);
  assert.ok(q0 < 0.15 * q, `no drift: q̂ ${q0}`);
});

test('smoothCompare / smoothOne: with drift the fitted smoother beats the raw chain-ladder ultimate at the young years, and sits near the true-q reference', () => {
  const w = world({ J: 8, T: 10, volume: 5000 }), c = U.smoothCompare(w, { n: 40, seed: 2, theta: 18, drift: 0.05 });
  for (let a = 0; a < 3; a++) { assert.ok(c.fitted[a] < c.raw[a], `lag ${a}: ${c.fitted[a]} vs ${c.raw[a]}`); assert.ok(c.fitted[a] < 1.3 * c.known[a], `lag ${a} near the reference`); }
  assert.ok(c.p[0] < c.p[1] && c.p[1] < c.p[2], 'older years are more developed');
  const o = U.smoothOne(w, { seed: 2, theta: 18, drift: 0.05, region: 3 });
  assert.equal(o.rows.length, 10); o.rows.forEach((r) => { assert.ok(r.se > 0 && Number.isFinite(r.smooth)); });
});
