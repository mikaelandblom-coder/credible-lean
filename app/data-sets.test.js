// Public data sets (PLAN-ultimates U1a): the CAS Schedule P loader and its Development adapter.
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const DS = require('./data-sets.js');
const DV = require('./development.js');

const text = fs.readFileSync(path.join(__dirname, '..', 'studies', 'data', 'cas-wkcomp-lags.csv'), 'utf8');
const ds = DS.casParse(text);

test('CAS wkcomp: shape of the file', () => {
  assert.equal(ds.companies.length, 132);
  assert.equal(ds.S, 10);
  assert.equal(ds.ay0, 1988);
  assert.equal(DS.usable(ds).length, 65); // the other 67 have a zero or negative premium in some accident year
});

test('CAS wkcomp: a known cell and a known triangle sum', () => {
  const c = ds.companies.find((x) => x.code === 86);
  assert.equal(c.incur[0][0], 367404);   // company 86, AY 1988, lag 1
  assert.equal(c.paid[0][9], 325322);    // lag 10
  const t = DS.casTriangle(ds, { company: 86 });
  assert.equal(t.tri[0][0], 367404);
  assert.equal(t.final[0], 347762);
  assert.equal(t.w[0], 394742);
  // the cut: the newest year has one cell, the oldest ten; nothing below the diagonal
  t.tri.forEach((row, s) => row.forEach((v, a) => assert.equal(v === null, s + a > 9, `cell ${s},${a}`)));
  const seen = t.tri.flat().filter((v) => v !== null).reduce((x, y) => x + y, 0);
  assert.equal(seen, 12904826);
  assert.equal(t.final.reduce((x, y) => x + y, 0), 1705705); // the ten lag-10 values
  const all = DS.casTriangle(ds, { company: 'all' });
  assert.equal(all.tri.flat().filter((v) => v !== null).reduce((x, y) => x + y, 0), 81266504);
  assert.equal(all.w[9], 1939652);
  assert.equal(DS.casTriangle(ds, { company: 86, measure: 'paid' }).tri[9][0], 691);
});

test('the same fit code serves the real triangle: estimate runs and returns one row per year still developing', () => {
  const t = DS.casTriangle(ds, { company: 'all' }), est = DV.estimate(t.tri, t.w, { fitZ: false });
  assert.equal(est.rows.length, 9);
  for (const r of est.rows) for (const m of ['cl', 'bf', 'gb']) assert.ok(Number.isFinite(r[m]) && r[m] > 0, `${m} ${r.s}`);
  // the ultimates are of the right size against the 10-year value (a coarse sanity bound, not a claim)
  for (const r of est.rows) assert.ok(Math.abs(r.cl / t.final[r.s] - 1) < 0.5, `year ${r.s}`);
});

test('scoring over companies: every method has a finite error, 61 of the 65 usable companies fit', () => {
  const sc = DS.casScore(ds, (tri, w) => DV.estimate(tri, w, { fitZ: false }));
  assert.equal(sc.n + sc.skipped, 65); assert.equal(sc.n, 61);
  for (const m of ['bf', 'gb', 'cl']) assert.ok(sc.methods[m].rms > 0 && sc.methods[m].rms < 5, m);
  assert.equal(sc.byYear.length, 9);
});

test('bad files fail loudly', () => {
  const head = 'GRCODE,AY,LAG,PREM,INCUR,PAID\n';
  assert.throws(() => DS.casParse(''), /empty/);
  assert.throws(() => DS.casParse('GRCODE,AY,LAG,PREM,INCUR\n1,1988,1,5,5\n'), /missing column PAID/);
  assert.throws(() => DS.casParse(head + '1,1988,1,5,x,5\n'), /INCUR = "x" is not a number/);
  assert.throws(() => DS.casParse(head + '1,1988,1,5,5\n'), /5 fields, expected 6/);
  assert.throws(() => DS.casParse(head + '1,1988,1,5,5,5\n1,1988,1,5,5,5\n1,1989,1,5,5,5\n'), /appears twice|do not form/);
  assert.throws(() => DS.casParse(head + '1,1988,1,5,5,5\n1,1988,2,5,5,5\n1,1989,1,5,5,5\n1,1989,2,5,5,5\n1,1991,1,5,5,5\n'), /not consecutive/);
  // a company with a missing cell
  const cells = []; for (const co of [1, 2]) for (const ay of [1988, 1989]) for (const lag of [1, 2]) if (!(co === 2 && ay === 1989 && lag === 2)) cells.push(`${co},${ay},${lag},5,5,5`);
  assert.throws(() => DS.casParse(head + cells.join('\n')), /company 2 is missing AY 1989, lag 2/);
  assert.throws(() => DS.casParse(head + '1,1988,1,5,5,5\n1,1988,2,6,5,5\n1,1989,1,5,5,5\n1,1989,2,5,5,5\n'), /premium changes/);
  assert.throws(() => DS.casTriangle(ds, { company: 999999 }), /no company/);
  assert.throws(() => DS.casTriangle(ds, { measure: 'x' }), /unknown measure/);
});
