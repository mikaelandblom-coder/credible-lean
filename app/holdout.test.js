// Node tests for app/holdout.js: node app/holdout.test.js
'use strict';
const assert = require('assert');
const E = require('./engine.js'), CR = require('./crossed.js'), TL = require('./lines.js'), LY = require('./layers.js');
const H = require('./holdout.js');

let n = 0;
const test = (name, f) => { f(); n++; console.log('ok', name); };

const worlds = {
  regions: E.makeWorld(Object.assign({}, E.DEFAULTS)),
  crossed: CR.makeWorld(CR.DEFAULTS),
  layers: LY.makeWorld(LY.DEFAULTS),
  lines: TL.makeWorld(TL.DEFAULTS),
};

test('loss: volume-weighted, cells without volume left out', () => {
  assert.strictEqual(H.loss([1, 2, 9], [0, 0, 0], [1, 3, 0]), (1 + 12) / 4);
});

for (const [name, ad] of Object.entries(H.ADAPTERS)) {
  const world = worlds[name], ids = Object.keys(ad.fits());
  const s = ad.draw(world, E.rng(7)), T = ad.years(s.data);

  test(`${name}: truncation keeps the years before t0 and the observed year is year t0`, () => {
    const tr = ad.truncate(s.data, 3);
    assert.strictEqual(ad.years(tr), 3);
    const ob = ad.observed(s.data, 3);
    assert.strictEqual(ob.x.length, ob.w.length);
    assert.ok(ob.x.every(Number.isFinite) && ob.w.every((w) => w >= 0));
  });

  test(`${name}: every fit predicts every cell from the training years`, () => {
    for (const id of ids) {
      const p = ad.predict(id, ad.truncate(s.data, 3));
      assert.strictEqual(p.length, ad.observed(s.data, 3).x.length, id);
      assert.ok(p.every(Number.isFinite), id);
    }
  });

  test(`${name}: a fit against itself never differs`, () => {
    const c = H.compare(ad, s.data, ids[0], ids[0], { burn: 3 });
    assert.strictEqual(c.origins.length, T - Math.max(3, ad.minTrain));
    assert.ok(c.d.every((x) => x === 0));
    assert.strictEqual(c.verdict, 'none');
  });
}

test('regions: the BLUP beats own means on held-out years, as on the true levels', () => {
  const ad = H.ADAPTERS.regions, p = H.mergePower([H.power(ad, worlds.regions, 'blup', 'own', 40, 11, { burn: 3 })]);
  assert.ok(p.trueDiff < 0, 'BLUP truly better');
  assert.ok(p.A > p.B, 'and the test picks it more often than own means');
});

test('scores minus truth: the mean held-out difference matches the true difference (CrossFit)', () => {
  // E[score_A − score_B] = E[loss_A − loss_B] on the true levels (integral_heldOutScore_sub): over many
  // draws the two averages agree within Monte Carlo error.
  const ad = H.ADAPTERS.regions, world = worlds.regions, r = E.rng(3);
  let obs = 0, tru = 0, obs2 = 0, m = 200;
  for (let k = 0; k < m; k++) {
    const s = ad.draw(world, r), c = H.compare(ad, s.data, 'bs', 'own', { burn: 3 });
    let td = 0;
    for (const t0 of c.origins) {
      const tr = ad.truncate(s.data, t0), w = ad.observed(s.data, t0).w, lev = s.level(t0);
      td += H.loss(ad.predict('bs', tr), lev, w) - H.loss(ad.predict('own', tr), lev, w);
    }
    const od = c.d.reduce((a, x) => a + x, 0) / c.d.length;
    obs += od; obs2 += od * od; tru += td / c.origins.length;
  }
  obs /= m; tru /= m;
  const se = Math.sqrt((obs2 / m - obs * obs) / m);
  assert.ok(Math.abs(obs - tru) < 4 * se, `held-out ${obs} against true ${tru} (SE ${se})`);
});

console.log(`${n} tests passed`);
