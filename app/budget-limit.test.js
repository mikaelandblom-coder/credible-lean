// app/engine.js: the opt-in budget on the adjustments (Findings 170, 186; S234). Run: node --test app/budget-limit.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const E = require('./engine.js');
const { close, sum } = require('./test-util.js');

const world = E.makeWorld({ J: 8, T: 5 });
const own = (d) => d.X.map((row, j) => sum(row.map((x, t) => d.w[j][t] * x)) / sum(d.w[j]));
const G = (d, r) => sum(d.w.map((w, j) => sum(w) * (r[j] - own(d)[j]) ** 2));

/** One small cohort at another level, the others large and alike but for a little noise. */
function farOut(M, seed) {
  const u = E.rng(seed), normal = () => Math.sqrt(-2 * Math.log(1 - u())) * Math.cos(2 * Math.PI * u());
  const mu = Array.from({ length: 10 }, (_, j) => (j ? 0 : 3)), w = mu.map((_, j) => Array(5).fill(j ? M : 1));
  return { mu, data: { w, X: mu.map((l, j) => w[j].map((v) => l + normal() / Math.sqrt(v))) } };
}

test('budgetLimit is the rule of S234 (studies/runs/budget-guard.js): y + min(1, √(Σsⱼ/G))(r − y)', () => {
  const r = E.rng(5);
  let bound = 0, free = 0;
  for (let k = 0; k < 200; k++) {
    const data = k % 2 ? E.draw(world, r).data : farOut(100, k).data, f = E.FITS['corrBS/3'](data), out = E.budgetLimit(f, data), y = own(data);
    const s = data.X.map((row, j) => sum(row.map((v, t) => data.w[j][t] * (v - y[j]) ** 2)) / (row.length - 1));
    const g = Math.min(1, Math.sqrt(sum(s) / G(data, f.rates)));
    out.rates.forEach((v, j) => close(v, y[j] + g * (f.rates[j] - y[j]), 1e-9, 'rate'));
    out.z.forEach((z, j) => close(out.rates[j], z * y[j] + (1 - z) * f.mu, 1e-9, 'still a blend, with z'));
    assert.ok(G(data, out.rates) <= sum(s) * (1 + 1e-9), 'within the budget');
    if (out.budget.binds) { bound++; assert.ok(out.notes.some((n) => /budget binds/.test(n)) && out.steps.at(-1).name === 'budget'); }
    else { free++; assert.equal(out.rates, f.rates); assert.deepEqual(out.notes, f.notes); }
  }
  assert.ok(bound > 0 && free > 0, `binds ${bound}, free ${free}`);
});

test('a small cohort far out among large ones that agree: the limit cuts the loss', () => {
  const { mu, data } = farOut(1e4, 1), f = E.FITS['corrBS/3'](data), out = E.budgetLimit(f, data);
  const loss = (r) => sum(data.w.map((w, j) => sum(w) * (r[j] - mu[j]) ** 2));
  assert.ok(out.budget.binds && loss(out.rates) < loss(f.rates), `${loss(f.rates)} → ${loss(out.rates)}`);
});

test('a total that was kept stays kept; a cohort without a year keeps its rate, one with a single year adds nothing', () => {
  const { data } = farOut(1e4, 2), kept = E.budgetLimit(E.keepTotal(E.FITS['corrBS/3'](data), data), data);
  assert.ok(kept.budget.binds && kept.balanced);
  close(sum(data.w.map((w, j) => sum(w) * (kept.rates[j] - own(data)[j]))), 0, 1e-6, 'total');
  const ragged = { w: data.w.map((w, j) => (j === 1 ? w.map(() => 0) : j === 2 ? w.map((v, t) => (t ? 0 : v)) : w)), X: data.X };
  const f = E.FITS['corrBS/3'](ragged), out = E.budgetLimit(f, ragged);
  assert.equal(out.rates[1], f.rates[1]);
  assert.ok(out.rates.every(Number.isFinite) && Number.isFinite(out.budget.B));
});
