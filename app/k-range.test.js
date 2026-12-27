// app/engine.js: the opt-in resampled range for k and its cost at the ends (Finding 141, S225). Run: node --test app/k-range.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const E = require('./engine.js');
const { close } = require('./test-util.js');

const world = E.makeWorld({ J: 40, T: 5 }), { data } = E.draw(world, E.rng(7));

test('kRange: k is the fit’s, inside its range, repeatable; the costs are the squared relative errors of Finding 141', () => {
  const r = E.kRange(data, { B: 400 }), f = E.fitBS(data);
  close(r.k, f.sigma2 / f.tau2, 1e-12, 'k');
  assert.ok(r.lo <= r.k && r.k <= r.hi, `${r.lo} ${r.k} ${r.hi}`);
  assert.deepEqual(E.kRange(data, { B: 400 }), r);
  const w = data.w[0].reduce((s, x) => s + x, 0), c = r.cohorts[0], z = w / (w + r.lo);
  close(c.ifLo.avg, (1 - c.z / z) ** 2, 1e-12, 'avg');
  close(c.ifLo.own, (1 - (1 - c.z) / (1 - z)) ** 2, 1e-12, 'own');
});

test('kRange: with no spread between cohorts k is infinite and the costs stay defined', () => {
  const flat = { X: [[1, 2], [2, 1], [1, 2]], w: [[1, 1], [1, 1], [1, 1]] };
  const r = E.kRange(flat, { B: 50 });
  assert.equal(r.k, Infinity);
  assert.equal(r.noSpread, 1);
  assert.deepEqual(r.cohorts[0].ifLo, { avg: 0, own: 0 });
});
