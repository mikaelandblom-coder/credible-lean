// Tests for app/monthly-ultimates.js (PLAN-ultimates U5, app step, Monthly part): estimated ultimates as pricing data in the Monthly world,
// on top of the known-extra-covariance MINQUE and BLUP of app/monthly.js (tests in app/monthly.test.js).
// Run: node --test app/monthly-ultimates.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const M = require('./monthly.js');
const MU = require('./monthly-ultimates.js');
const { close, sum } = require('./test-util.js');

const world = (p) => M.makeWorld(p || {});

test('monthlyPattern: increasing, ends at 1, increments sum to 1; θ is in months', () => {
  const { P, y } = MU.monthlyPattern(6, 24);
  for (let k = 1; k < 24; k++) assert.ok(P[k] > P[k - 1]);
  close(P[23], 1, 1e-12, 'end'); close(sum(y), 1, 1e-12, 'increments');
  close(P[0], (1 - Math.exp(-1 / 6)) / (1 - Math.exp(-24 / 6)), 1e-12, 'first month after one month');
});

test('drawMonthlyTriangles: the world\'s own cells (same stream as drawFuture), development noise sums to the process noise, fully developed ratio = X', () => {
  const w = world({ J: 3 }), pat = MU.monthlyPattern(6, 24), d = MU.drawMonthlyTriangles(w, pat, M.rng(4)), f = M.drawFuture(w, M.rng(4));
  assert.deepEqual(d.data.X, f.data.X); assert.deepEqual(d.future, f.future); assert.deepEqual(d.target, f.target);
  for (let j = 0; j < 3; j++) for (let t = 0; t < 24; t++) {
    close(d.full[j][t], d.data.X[j][t], 1e-9, `full ${j},${t}`);
    assert.equal(d.tris[j][t].filter((x) => x !== null).length, 24 - t, 'observed development months of accident month t');
  }
  close(d.tris[0][0][23] / w.w[0][0], d.data.X[0][0], 1e-9, 'the oldest month is complete');
});

test('drawMonthlyTriangles: each increment has variance w s² yₖ around w ℓ yₖ and different development months are uncorrelated (the additive model)', () => {
  const w = world({ J: 2 }), pat = MU.monthlyPattern(6, 24), r = M.rng(8), { y } = pat;
  let n = 0, z2 = 0, zz = 0, nzz = 0;
  for (let i = 0; i < 80; i++) {
    const d = MU.drawMonthlyTriangles(w, pat, r);
    for (let j = 0; j < 2; j++) for (let t = 0; t < 24; t++) {
      const W = w.w[j][t], zs = [];
      for (let k = 0; k <= 23 - t; k++) {
        const inc = d.tris[j][t][k] - (k ? d.tris[j][t][k - 1] : 0);
        zs.push((inc - W * d.level[j][t] * y[k]) / Math.sqrt(W * w.truth.s2[j] * y[k]));
      }
      zs.forEach((z, k) => { n++; z2 += z * z; if (k) { zz += z * zs[k - 1]; nzz++; } });
    }
  }
  assert.ok(Math.abs(z2 / n - 1) < 0.06, `mean z² ${z2 / n}`);
  assert.ok(Math.abs(zz / nzz) < 0.05, `neighbouring development months' correlation ${zz / nzz}`);
});

test('estimatedData: the oldest month is exact, maturity rises with age, Σ is a symmetric T × T block with month 0 left out', () => {
  const w = world({ J: 3 }), d = MU.drawMonthlyTriangles(w, MU.monthlyPattern(6, 24), M.rng(5)), est = MU.estimatedData(w, d);
  for (let j = 0; j < 3; j++) {
    close(est.X[j][0], d.data.X[j][0], 1e-9, 'oldest month = fully developed ratio'); assert.equal(est.p[j][0], 1);
    assert.ok(est.p[j][23] < est.p[j][12] && est.p[j][12] < est.p[j][3], 'younger months are less developed');
    const S = est.Sigma[j];
    assert.equal(S.length, 24); assert.ok(S[0].every((x) => x === 0) && S.every((row) => row[0] === 0));
    S.forEach((row, a) => row.forEach((v, b) => close(v, S[b][a], 1e-9, 'symmetric')));
  }
});

test('the model the fit assumes for a chain-ladder ratio is calibrated: s²/(w p̂) + Σ_tt against the simulated squared error against the level (latest 12 months, within 15%)', () => {
  const w = world(), pat = MU.monthlyPattern(6, 24), r = M.rng(9);
  let emp = 0, mod = 0;
  for (let i = 0; i < 100; i++) {
    const d = MU.drawMonthlyTriangles(w, pat, r), est = MU.estimatedData(w, d);
    for (let j = 0; j < w.J; j++) for (let t = 12; t < 24; t++) {
      emp += (est.X[j][t] - d.level[j][t]) ** 2;
      mod += est.Sigma[j][t][t] + w.truth.s2[j] / (w.w[j][t] * est.p[j][t]);
    }
  }
  assert.ok(Math.abs(mod / emp - 1) < 0.15, `model ${mod} vs simulated ${emp}`);
});

test('everything developed (a very fast pattern): the three treatments predict alike', () => {
  const w = world(), d = MU.drawMonthlyTriangles(w, MU.monthlyPattern(0.2, 24), M.rng(3)), est = MU.estimatedData(w, d), f = MU.fitTreatments(w, d, est);
  f.ideal.pred.forEach((x, j) => { close(f.asExact.pred[j], x, 0.01, `as exact ${j}`); close(f.estimated.pred[j], x, 0.01, `estimated ${j}`); });
});

test('fitTreatments: nothing falls back on the default world and Σ enters only the estimated fit', () => {
  const w = world(), d = MU.drawMonthlyTriangles(w, MU.monthlyPattern(6, 24), M.rng(6)), est = MU.estimatedData(w, d), f = MU.fitTreatments(w, d, est);
  for (const k of MU.KEYS) { assert.equal(f[k].fallback, false, k); assert.equal(f[k].pred.length, w.J); assert.ok(f[k].pred.every(Number.isFinite), k); }
  const a = MU.predict({ J: w.J, Y: w.Y, w: d.data.w, X: est.X }, null), b = MU.predict({ J: w.J, Y: w.Y, w: d.data.w, X: est.X }, est.Sigma);
  assert.notDeepEqual(a.pred, b.pred);
});

test('collect / merge / summarize: reproducible from the seed, chunks add up', () => {
  const w = world(), a = MU.collect(w, { n: 2, seed: 3 }), b = MU.collect(w, { n: 2, seed: 3 }), c = MU.collect(w, { n: 3, seed: 4 });
  assert.deepEqual(a, b);
  const m = MU.merge([a, c]);
  assert.equal(m.n, 5); close(m.se.estimated, a.se.estimated + c.se.estimated, 1e-12, 'sum'); close(m.vol, a.vol + c.vol, 1e-12, 'volume');
  const s = MU.summarize(w, m);
  assert.ok(s.floor > 0 && s.young >= 0 && s.young <= 1 && s.maturityLast12 > 0 && s.maturityLast12 <= 1.05);
});

test('a slow pattern makes "as exact" cost more than a fast one, estimating helps, and ideal beats as exact (a check of the page in the default world, not a general result)', () => {
  const w = world(), fast = MU.compare(w, { n: 25, seed: 3, theta: 3 }), slow = MU.compare(w, { n: 25, seed: 3, theta: 12 });
  assert.ok(fast.floor > 0 && slow.ideal.mse < slow.asExact.mse, 'ideal beats as exact when the pattern is slow');
  // draw to draw the excess varies a lot (4 cohorts, one next-12-month mean each): only the direction is asserted (it held at seeds 1–5, 25 draws)
  assert.ok(slow.asExact.excess > fast.asExact.excess && slow.asExact.excess > 0.3, `as exact: slow ${slow.asExact.excess} vs fast ${fast.asExact.excess}`);
  for (const c of [fast, slow]) assert.ok(c.estimated.excess < c.asExact.excess, `estimated ${c.estimated.excess} < as exact ${c.asExact.excess} (θ = ${c.theta})`);
  assert.ok(slow.young > fast.young && slow.maturityLast12 < fast.maturityLast12);
});
