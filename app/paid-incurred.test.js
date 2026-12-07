// Two sources for one accident year (PLAN-ultimates U6): the disagreement flag and the counts × severity year sums.
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const D = require('./development.js');
const E = require('./engine.js');
const { close } = require('./test-util.js');

test('disagree: fires on a gap larger than the combined SE, quiet on an agreeing pair, silent without an SE', () => {
  const far = D.disagree({ v: 100, se: 3 }, { v: 90, se: 4 });          // gap 10, combined SE 5
  assert.equal(far.flag, true); close(far.se, 5, 1e-12, 'se'); close(far.z, 2, 1e-12, 'z');
  const near = D.disagree({ v: 100, se: 3 }, { v: 102, se: 4 });        // gap 2 < 5
  assert.equal(near.flag, false); close(near.z, -0.4, 1e-12, 'z');
  assert.equal(D.disagree({ v: 100, se: 3 }, { v: 100, se: 3 }).flag, false, 'identical');
  assert.equal(D.disagree({ v: 100, se: 3 }, { v: 90 }).flag, null, 'no SE on one side: nothing to compare against');
  assert.equal(D.disagree({ v: 100, se: 3 }, null).flag, null);
  assert.equal(D.disagree({ v: 100, se: 0 }, { v: 90, se: 0 }).flag, true, 'zero SE, nonzero gap');
  assert.equal(D.disagree({ v: 100, se: 3 }, { v: 90, se: 4 }, 3).flag, false, 'k = 3 widens the band');
});

test('disagree on real fits: a triangle against itself is quiet, against a 1.6× copy every developing year fires', () => {
  const world = D.makeWorld({ S: 18, volume: 100, levelSd: 0.15, noise: 0.3 }), data = D.draw(world, E.rng(7));
  const sl = D.aggregate(data, 'cover', false)[1], big = sl.tri.map((row) => row.map((v) => (v === null ? null : 1.6 * v)));
  const a = D.ultimateSE(sl.tri, data.w), same = D.ultimateSE(sl.tri, data.w), b = D.ultimateSE(big, data.w);
  const se = (R, i) => Math.sqrt(R.cov.gb[i][i]);
  a.est.rows.forEach((x, i) => {
    assert.equal(D.disagree({ v: x.gb, se: se(a, i) }, { v: same.est.rows[i].gb, se: se(same, i) }).flag, false, `same, year ${i}`);
    assert.equal(D.disagree({ v: x.gb, se: se(a, i) }, { v: b.est.rows[i].gb, se: se(b, i) }).flag, true, `1.6×, year ${i}`);
  });
});

test('productYears: a year is the sum of its months’ product (and direct) ultimates, the oldest month counted as complete', () => {
  const world = D.makeWorld({ S: 18, volume: 100, levelSd: 0.15, noise: 0.3 }), data = D.draw(world, E.rng(3));
  const sl = D.aggregate(data, 'total', false)[0], rows = D.fitProduct(sl, data.w).rows, py = D.productYears(sl, data.w);
  assert.equal(py.length, 2);
  let y0 = sl.tri[0][17], d0 = sl.tri[0][17]; for (let s = 1; s <= 11; s++) { y0 += rows[s - 1].product; d0 += rows[s - 1].direct; }
  close(py[0].product, y0, 1e-9 * Math.abs(y0), 'year 1 product'); close(py[0].direct, d0, 1e-9 * Math.abs(d0), 'year 1 direct');
  let y1 = 0; for (let s = 12; s <= 17; s++) y1 += rows[s - 1].product;
  close(py[1].product, y1, 1e-9 * Math.abs(y1), 'year 2 product');
  assert.throws(() => D.productYears({ tri: sl.tri }, data.w), 'needs the claim counts');
});

test('levelRatio / rescale: a triangle that is 1.6× another differs by 1.6 at the oldest year; rescaled, the flag goes quiet', () => {
  const world = D.makeWorld({ S: 18, volume: 100, levelSd: 0.15, noise: 0.3 }), data = D.draw(world, E.rng(7));
  const sl = D.aggregate(data, 'cover', false)[1], big = sl.tri.map((row) => row.map((v) => (v === null ? null : 1.6 * v)));
  const r = D.levelRatio(big, sl.tri); close(r, 1.6, 1e-12, 'ratio');
  const a = D.ultimateSE(big, data.w), b = D.ultimateSE(sl.tri, data.w), se = (R, i) => Math.sqrt(R.cov.gb[i][i]);
  a.est.rows.forEach((x, i) => {
    const raw = D.disagree({ v: x.gb, se: se(a, i) }, { v: b.est.rows[i].gb, se: se(b, i) });
    const adj = D.disagree({ v: x.gb, se: se(a, i) }, D.rescale({ v: b.est.rows[i].gb, se: se(b, i) }, r));
    assert.equal(raw.flag, true, `raw ${i}`); assert.equal(adj.flag, false, `rescaled ${i}`);
  });
  assert.ok(Number.isNaN(D.levelRatio(big, sl.tri.map((row) => row.map((v) => (v === null ? null : 0))))), 'non-positive base gives NaN');
});
