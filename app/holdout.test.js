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

test('Finding 65: the level share M/(M + N) of a held-out score, its cap, and what it does with history', () => {
  const world = E.makeWorld({ rho: 0.5 }), r = E.rng(65), { data } = E.draw(world, r);
  const ls = E.levelShare(data), wn = E.nextVolumes(data), W = wn.reduce((a, x) => a + x, 0);
  assert.ok(Math.abs(ls.N - E.fitVC(data).sigma2.reduce((a, x) => a + x, 0) / W) < 1e-12, 'N = Σ σ̃ⱼ²/W');
  assert.ok(Math.abs(ls.share - ls.M / (ls.M + ls.N)) < 1e-12 && ls.share > 0 && ls.share < 1);
  assert.ok(ls.cap >= 0 && ls.cap <= ls.share + 1e-15, 'cap = (1 − 1/κ)·share ≤ share');
  // Plug-in against the truth (true K, τ², σⱼ²), mean over draws.
  const K = E.trueK(world), t2 = world.truth.tau2, bw = E.bestBlendWeights(K, t2), wt = world.w.map((row) => row.reduce((a, x) => a + x, 0) / world.T), Wt = wt.reduce((a, x) => a + x, 0);
  const Mt = bw.z.reduce((a, z, j) => a + wt[j] / Wt * E.blendMSE(K, t2, bw.b, bw.s2, j, z), 0), Nt = world.truth.sigmaj2.reduce((a, x) => a + x, 0) / Wt;
  let m = 0; const R = 60;
  for (let k = 0; k < R; k++) m += E.levelShare(E.draw(world, r).data).share / R;
  const tru = Mt / (Mt + Nt);
  assert.ok(m > 0.5 * tru && m < 2 * tru, `plug-in share ${m} against true ${tru}`);
  // Shorter history: a larger share (the only place a richer fit can pay held out).
  const sh = (T) => { const w = E.makeWorld({ rho: 0.5, T }), rr = E.rng(7); let x = 0; for (let k = 0; k < 30; k++) x += E.levelShare(E.draw(w, rr).data).share / 30; return x; };
  const s3 = sh(3), s12 = sh(12);
  assert.ok(s3 > 1.5 * s12, `share with T = 3 (${s3}) well above T = 12 (${s12})`);
  // compare() carries it for regions only.
  const c = H.compare(H.ADAPTERS.regions, data, 'blup', 'bs', { burn: 3 });
  assert.ok(c.share && c.share.share > 0 && c.share.cap <= c.share.share + 1e-15);
  assert.equal(H.levelShareOf(H.ADAPTERS.crossed, CR.draw(worlds.crossed, E.rng(1)).data, {}), null);
  console.log(`  level share: plug-in ${(100 * m).toFixed(1)}% vs true ${(100 * tru).toFixed(1)}%; T = 3: ${(100 * s3).toFixed(1)}%, T = 12: ${(100 * s12).toFixed(1)}%; this draw's cap ${(100 * ls.cap).toFixed(2)}% (κ̂ ${ls.kappa.toFixed(2)})`);
});

console.log(`${n} tests passed`);
