// Tests for app/development.js: the development view (cumulative incurred per development month, by cover and layer).
// Run: node --test app/development.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const D = require('./development.js');
const E = require('./engine.js');
const { close, sum } = require('./test-util.js');

test('Each accident month is seen once more than the next: today has one data point, last month two', () => {
  const w = D.makeWorld({ S: 12 }), data = D.draw(w, E.rng(1)), nCell = D.COVERS.length * D.LAYERS.length;
  assert.equal(data.cells.length, nCell * sum(Array.from({ length: 12 }, (_, s) => 12 - s)));
  for (const s of [0, 5, 10, 11]) {
    const as = new Set(data.cells.filter((q) => q.s === s && q.c === 0 && q.l === 0).map((q) => q.a));
    assert.deepEqual([...as].sort((a, b) => a - b), Array.from({ length: 12 - s }, (_, a) => a));
  }
  assert.ok(data.cells.every((q) => q.t === q.s + q.a && q.t <= 11), 'nothing after today');
});

test('Granularity only regroups: the total is the sum of the covers and of the cover × layer slices, cell by cell', () => {
  const data = D.draw(D.makeWorld({ S: 10 }), E.rng(2));
  const tot = D.aggregate(data, 'total')[0].tri, cov = D.aggregate(data, 'cover'), cl = D.aggregate(data, 'coverLayer');
  assert.equal(cov.length, 3); assert.equal(cl.length, 9);
  for (let s = 0; s < 10; s++) for (let a = 0; a < 10; a++) {
    if (a > 9 - s) { assert.equal(tot[s][a], null); continue; }
    close(sum(cov.map((x) => x.tri[s][a])), tot[s][a], 1e-12, 'covers');
    close(sum(cl.map((x) => x.tri[s][a])), tot[s][a], 1e-12, 'slices');
  }
});

test('Without noise the cumulative incurred follows the pattern and grows with the development month; per volume divides by volume', () => {
  const w = D.makeWorld({ S: 14, noise: 0, levelSd: 0 }), data = D.draw(w, E.rng(3));
  for (const q of data.cells) close(q.x, q.mu, 1e-12, 'x = expected');
  const tri = D.aggregate(data, 'cover')[1].tri, pv = D.aggregate(data, 'cover', true)[1].tri;
  for (let s = 0; s < 14; s++) for (let a = 0; a + s < 14; a++) {
    if (a > 0) assert.ok(tri[s][a] > tri[s][a - 1]);
    close(pv[s][a] * w.w[s], tri[s][a], 1e-12, 'per volume');
  }
});

test('The draw is reproducible from the seed; the CSV has one row per cell', () => {
  const w = D.makeWorld({ S: 6 }), a = D.draw(w, E.rng(7)), b = D.draw(w, E.rng(7));
  assert.deepEqual(a.cells, b.cells);
  assert.equal(D.toCSV(a).trim().split('\n').length, a.cells.length + 1);
});

test('The level shock has mean one: the average cumulative incurred matches the expected pattern', () => {
  const w = D.makeWorld({ S: 4, levelSd: 0.3, noise: 0.3 }), r = E.rng(5), n = 4000;
  let x = 0, mu = 0;
  for (let k = 0; k < n; k++) { const q = D.draw(w, r).cells.find((c) => c.s === 0 && c.a === 3 && c.c === 1 && c.l === 0); x += q.x / n; mu = q.mu; }
  close(x, mu, 0.03, 'mean');
});
