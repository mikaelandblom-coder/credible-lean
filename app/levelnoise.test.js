// app/engine.js: the level-noise note on corrBS's region variances (Finding 117, S175).
// Run: node --test app/levelnoise.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const E = require('./engine.js');
const { sum } = require('./test-util.js');

// S175-like world (studies/runs/levelnoise-bias.js): lognormal levels (CV 0.8, mean 1), J = 10, T = 6,
// volumes lognormal CV 1, variance σⱼ² = φ μⱼᵖ, standardized gamma(4) noise.
function draws(p, R, seed) {
  const J = 10, T = 6, u = E.rng(seed), sL = Math.sqrt(Math.log(1.64)), sV = Math.sqrt(Math.log(2));
  const phi = 0.64 * T / 2 / (Math.exp(p * p * sL * sL / 2 - p * sL * sL / 2) || 1), out = [];
  for (let r = 0; r < R; r++) {
    const mu = Array.from({ length: J }, () => Math.exp(sL * u.normal() - sL * sL / 2));
    const v = Array.from({ length: J }, () => Math.exp(sV * u.normal() - sV * sV / 2));
    const X = mu.map((x, j) => Array.from({ length: T }, () => x + Math.sqrt(phi * x ** p / v[j]) * (u.gamma(4) - 4) / 2));
    out.push({ X, w: v.map((x) => new Array(T).fill(x)) });
  }
  return out;
}
const hasNote = (f) => f.notes.some((n) => n.includes('Finding 117'));
const share = (ds, o) => ds.filter((d) => hasNote(E.fitVC(d, o))).length / ds.length;

test('Level-noise note: more often when the variance grows with the level; never on the pooled fit', () => {
  const flat = draws(0, 300, 11), tilted = draws(2, 300, 12);
  const a = share(flat, undefined), b = share(tilted, undefined);
  assert.ok(b > 0.6 && b > a + 0.3, `note shares: flat ${a}, variance ∝ μ² ${b}`);
  assert.equal(share(tilted, { pooled: true }), 0);
  const f = E.fitVC(tilted[0]);
  assert.ok(f.levelNoise && Number.isFinite(f.levelNoise.r));
  assert.equal(f.warnings.filter((w) => w.includes('Finding 117')).length, 0, 'a note, not a warning');
});

test('Level-noise note: the remedy it names works (pooled level less low than region variances, as S175)', () => {
  const ds = draws(2, 400, 13), bias = (o) => sum(ds.map((d) => E.fitVC(d, o).mu)) / ds.length - 1;
  assert.ok(bias() < -0.06, `region variances: ${bias()}`);
  assert.ok(bias({ pooled: true }) - bias() > 0.08, `pooled ${bias({ pooled: true })} vs region ${bias()}`);
});

test('Level-noise note: needs at least 8 regions', () => {
  const d = draws(2, 1, 14)[0], small = { X: d.X.slice(0, 5), w: d.w.slice(0, 5) };
  assert.equal(E.fitVC(small).levelNoise, null);
});
