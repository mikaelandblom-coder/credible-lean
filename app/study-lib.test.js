// Node tests for studies/runs/lib.js: node app/study-lib.test.js
'use strict';
const assert = require('assert');
const L = require('../studies/runs/lib.js'), { E } = L;

let n = 0;
const test = (name, f) => { f(); n++; console.log('ok', name); };

test('msd: weighted mean squared difference of two fits’ rates; a unit without weight is left out', () => {
  assert.strictEqual(L.msd([1, 2, 9], [0, 0, 0], [1, 3, 0]), (1 + 12) / 4);
  assert.strictEqual(L.msd([1, 2], [0, 0], [0, 0]), 0);
});

test('msd: the average of two fits has error (M0 + M1)/2 − S/4, so it beats both iff |M0 − M1| < S/2 (Finding 147)', () => {
  const world = E.makeWorld({ J: 8, T: 5, rho: 0.6, volume: 500 }), r = E.rng(1), a = L.fit('BS/1'), b = L.fit('own/1');
  const seen = [0, 0];
  for (let k = 0; k < 200; k++) {
    const { data, levels } = E.draw(world, r), x = a(data).rates, y = b(data).rates, w = data.w.map(L.sum);
    const se = (rates) => E.weightedSE(data, rates, levels), M0 = se(x), M1 = se(y), S = L.msd(x, y, w);
    const M = se(x.map((v, j) => (v + y[j]) / 2));
    assert.ok(Math.abs(M - ((M0 + M1) / 2 - S / 4)) <= 1e-12 * (M0 + M1));
    const beats = M < Math.min(M0, M1);
    assert.strictEqual(beats, Math.abs(M0 - M1) < S / 2);
    seen[+beats]++;
  }
  assert.ok(seen[0] > 0 && seen[1] > 0, 'both sides of the border occur');
});

console.log(`${n} tests passed`);
