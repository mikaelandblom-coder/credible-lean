'use strict';
// How wrong is the fitted k (Findings 128–137): the world-against-fit checks.
const test = require('node:test');
const assert = require('node:assert');
const E = require('./engine.js');

const near = (a, b, tol = 1e-9) => assert.ok(Math.abs(a - b) <= tol * (1 + Math.abs(b)), `${a} != ${b}`);
/** A fit with working noise ν·N and level variance λτ², built from the truth: k̂/k = ν/λ exactly. */
function rigged(world, lambda, nu) {
  const K = E.trueK(world), t = world.truth;
  return { K: K.map((row, i) => row.map((x, j) => nu * (x - t.L[i][j]) + (i === j ? lambda * t.tau2 : 0))), tau2: lambda * t.tau2 };
}

test('kCheck: a common k̂/k lands inside the ranges exactly up to their borders', () => {
  const w = E.makeWorld({ noiseSpread: 1 });
  for (const [r, tariff, own, model] of [[0.49, 'out', 'in', 'out'], [0.5, 'in', 'in', 'out'], [0.75, 'in', 'in', 'in'], [2, 'in', 'in', 'in'], [2.01, 'in', 'out', 'in']]) {
    const q = E.kCheck(rigged(w, 1.3, 1.3 * r), w);
    assert.equal(q.kind, 'one');
    near(q.min, r); near(q.max, r); near(q.worst, r);
    assert.ok(q.common && q.independent);
    assert.deepEqual([q.tariff, q.volume, q.own, q.model], [tariff, tariff, own, model], `r = ${r}`);
  }
});

test('kCheck: correlated noise excludes the model average; a wrong noise pattern is not covered by the others', () => {
  const w = E.makeWorld({ rho: 0.5 });
  const q = E.kCheck(rigged(w, 1, 1), w);
  assert.equal(q.model, 'correlated');
  assert.equal(q.tariff, 'in');
  const f = rigged(w, 1, 1);
  f.K = f.K.map((row, i) => row.map((x, j) => (i === j ? x : 0)));   // the correlation left out
  const p = E.kCheck(f, w);
  near(p.min, 1); near(p.max, 1);
  assert.ok(!p.common && p.worst < 0.5, `worst ${p.worst}`);   // the shared noise is understated many times over
  assert.deepEqual([p.tariff, p.volume, p.own], ['out', 'pattern-in', 'pattern-in']);
});

test('levelCheck: factor two between the level variances, and the noise against the smallest ratio', () => {
  const I = (a) => [[a, 0], [0, a]];
  const parts = (x, y) => [{ name: 'own', truth: 1, working: 1 / x }, { name: 'shared', truth: 1, working: 1 / y }];
  assert.ok(E.levelCheck(parts(3, 5.9), I(1), I(1)).noiseOK);
  assert.ok(!E.levelCheck(parts(3, 6.1), I(1), I(1)).within);
  assert.ok(E.levelCheck(parts(1, 1), I(2), I(1)).noiseOK);
  assert.ok(!E.levelCheck(parts(1, 1), I(2.01), I(1)).noiseOK);
  assert.ok(!E.levelCheck([parts(1, 1)[0], { name: 'shared', truth: 1, working: 0 }], I(1), I(1)).within);
  const w = E.makeWorld({ groups: 2, phi: 0.5 });
  const q = E.kCheck(E.fitBS(E.draw(w, E.rng(1)).data), w);   // no group variance in the fit
  assert.equal(q.kind, 'groups');
  assert.ok(!q.groups.within);
});

test('kCheck and kShare on fitted data', () => {
  const w = E.makeWorld({});
  const data = E.draw(w, E.rng(2)).data;
  assert.equal(E.kCheck(E.MODELS.own.fit(data), w), null);
  const f = E.fitBS(data), q = E.kCheck(f, w);
  near(q.min, (f.sigma2 / f.tau2) / (w.truth.sigma2 / w.truth.tau2));
  assert.ok(q.common);
  const c = E.kShare(w, 'bs', 50, 3);
  assert.equal(c.n, 50);
  assert.ok(c.tariff > 25 && c.tariff < 50 && c.atLeast34 <= c.atLeast);
});

test('worthCheck: Finding 128’s thresholds (J = 6, 10, 30; T = 5)', () => {
  for (const [J, z] of [[6, 0.47], [10, 0.37], [30, 0.23]]) {
    const w = E.makeWorld({ J, T: 5 });
    near(E.worthCheck(E.draw(w, E.rng(1)).data, false).threshold, z, 0.02);
  }
  assert.equal(E.worthCheck(E.draw(E.makeWorld({ J: 3 }), E.rng(1)).data, false), null);
});

test('ownWeightWhy: the comparison of Finding 130 has the sign of the own-data weight', () => {
  const w = E.makeWorld({ rho: 0.6 }), r = E.rng(5);
  let seen = 0;
  for (let k = 0; k < 100; k++) {
    for (const q of E.ownWeightWhy(E.fitVC(E.draw(w, r).data))) {
      if (q.c > 1) { assert.ok(q.shared > q.own); seen++; }
      if (q.c < 0) { assert.ok(q.shared > q.limit); seen++; }
      if (q.c >= 0 && q.c <= 1) assert.ok(q.b < 0 || q.b > 1);
    }
  }
  assert.ok(seen > 0);
});

test('fitCorr warns when the correlations cancel in sign (Finding 132), not for one common correlation', () => {
  const block = (s) => Array.from({ length: 6 }, (_, i) => Array.from({ length: 6 }, (_, j) => (i === j ? 1 : s(i, j))));
  const table = (R) => {   // data whose thesis Σ̂ has these correlations: years built from the Cholesky factor
    const L = E.cholesky(R), T = 6;
    const H = Array.from({ length: T }, (_, k) => Array.from({ length: T }, (__, t) => (t < k + 1 ? 1 : t === k + 1 ? -(k + 1) : 0) / Math.sqrt((k + 1) * (k + 2))));
    const X = R.map((_, i) => Array.from({ length: T }, (__, t) => 1 + 0.1 * i + L[i].reduce((s, x, k) => s + x * (H[k] ? H[k][t] : 0), 0)));
    return { X: X.slice(0, 5), w: X.slice(0, 5).map((row) => row.map(() => 100)) };
  };
  const mixed = E.fitCorr(table(block((i, j) => (i % 2 === j % 2 ? 0.8 : -0.8))));
  const common = E.fitCorr(table(block(() => 0.6)));
  assert.ok(mixed.flags.signCancel && mixed.warnings.some((m) => m.includes('Finding 132')));
  assert.ok(!common.flags.signCancel);
});
