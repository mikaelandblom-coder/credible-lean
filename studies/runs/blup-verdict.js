// S74. Purpose: a data-side choice between the BLUP and corrBS (PLAN Pending "Gain against price"; Finding 45).
// Candidate "price": the BLUP iff its exact gain on K̂ exceeds its bootstrapped extra price
// (blupGainPrice below: parametric bootstrap of the weight errors, Butar & Lahiri 2003). Compared with
// corrBS, the BLUP and "held-out" (S72: the better leave-one-year-out score of the balanced fits).
// Worlds and scoring as S72 (runs/recommended-fit.js): regime app / thesis / thesisShape, σⱼ spread 0–2,
// ρ ∈ {0, 0.3, 0.6, 0.9}, T ∈ {5, 10}, J = 8, gamma noise, balance switch on (cross-fitted level).
// Run: node studies/runs/blup-verdict.js [draws] [--jobs=k]
// On the library since 2026-12-23, the fits named as they are today (corrBS/3, BLUP/3); the script and engine of the saved
// output: scripts/studies.py show S74.
'use strict';
const L = require('./lib.js');
const { E, sum, range, dot } = L, { N, jobs } = L.args({ N: 400 }), corrBS = L.fit('corrBS/3'), BLUP = L.fit('BLUP/3');

/**
 * The BLUP against the blend on corrBS's K̂: gain against price (Finding 45, studies S73–S74).
 * gain: exact on K̂, (floor − BLUP)/floor with both scored on K̂ (CoreMoments.mse_blend_eq_blup_add).
 * price: the extra squared weight error of the BLUP over the blend, Σⱼ wⱼ*(‖d̂*ⱼ − d*ⱼ‖² − ‖ŵⱼ − wⱼ‖²)_K̂ /
 *   Σⱼ wⱼ* floorⱼ, by a parametric bootstrap from the fit (Butar & Lahiri 2003: g₃ without derivatives):
 *   draw data from K̂, τ̂², σ̃ⱼ², ρ̂ (normal noise, the volumes of the data), refit corrBS, compare the weights
 *   with those of K̂. First order this is blupPrice − blendPrice averaged over θ̂ (BlupPrice.tendsto_*);
 *   the bootstrap keeps clipping and shrinkage. No cross term 2E[AB].
 * True iff gain > price (B bootstrap draws); false when τ̂² = 0.
 */
function takeBlup(data, seed, B = 60) {
  const f = corrBS(data), { K, tau2: t2 } = f, J = K.length, T = data.X[0].length, js = range(J), wt = data.w.map(sum);
  if (!(t2 > 0)) return false;
  // rows of weights on the region means: the blend's zⱼ, b and the BLUP's d*ⱼ (at τ² = 0 both are the GLS mean)
  const rows = (Kx, tx) => {
    const { b, z } = E.bestBlendWeights(Kx, tx || 1);
    return tx > 0 ? [js.map((j) => b.map((x, i) => (i === j ? z[j] : 0) + (1 - z[j]) * x)), js.map((j) => E.blupWeight(Kx, tx, j))] : [js.map(() => b), js.map(() => b)];
  };
  const best = rows(K, t2), [floor, blup] = best.map((D) => sum(D.map((d, j) => wt[j] * E.linMse(K, t2, j, d))));
  const err = (D, k) => sum(D.map((d, j) => { const e = d.map((x, i) => x - best[k][j][i]); return wt[j] * dot(e, L.matVec(K, e)); }));
  const world = E.makeWorld({ J, T, rho: f.rho, normal: true }), r = E.rng(seed);
  world.w = data.w.map((row) => row.slice());
  Object.assign(world.truth, { mu: f.mu, tau2: t2, sigmaj2: f.sigma2.slice(), L: js.map((i) => js.map((k) => (i === k ? t2 : 0))) });
  const price = sum(range(B).map(() => { const g = corrBS(E.draw(world, r).data), [Gb, Gu] = rows(g.K, g.tau2); return err(Gu, 1) - err(Gb, 0); })) / B;
  return floor - blup > price;
}

const worlds = L.grid({ regime: ['app', 'thesis', 'thesisShape'], rho: [0, 0.3, 0.6, 0.9], noiseSpread: [0, 1, 2], T: [5, 10] })
  .filter((p) => p.regime !== 'thesisShape' || p.noiseSpread === 2);

function runWorld({ regime, ...p }) {
  const world = E.makeWorld({ ...p, ...L.regimes[regime] }), fl = E.floorBlend(world), r = E.rng(2026);
  const S = { floor: [], vc: [], blup: [], price: [], ho: [], rawVc: [], rawBlup: [] };
  const pick = { price: 0, ho: 0 }, bal = (fit) => (d) => E.balanceFit(fit(d), d, { target: 'crossFit' });
  for (let k = 0; k < N; k++) {
    const { levels, data } = E.draw(world, r), se = (rates) => E.weightedSE(data, rates, levels);
    const use = { price: takeBlup(data, 1 + k), ho: E.loyoLoss(data, bal(BLUP)) < E.loyoLoss(data, bal(corrBS)) };
    S.floor.push(se(fl.apply(data).rates)); S.rawVc.push(se(corrBS(data).rates)); S.rawBlup.push(se(BLUP(data).rates));
    S.vc.push(se(bal(corrBS)(data).rates)); S.blup.push(se(bal(BLUP)(data).rates));
    for (const id of ['price', 'ho']) { pick[id] += use[id]; S[id].push((use[id] ? S.blup : S.vc)[k]); }
  }
  const f = L.meanSE(S.floor).m, rel = Object.fromEntries(Object.entries(S).map(([k, x]) => [k, 100 * L.meanSE(x).m / f]));
  const best = rel.vc <= rel.blup ? 'vc' : 'blup';
  // paired differences the tables use: [name, minus]
  const d = Object.fromEntries([['blup', 'vc'], ['price', 'vc'], ['ho', 'vc'], ['vc', 'rawVc'], ['rawBlup', 'rawVc'], ['price', best, 'priceRegret'], ['ho', best, 'hoRegret']].map(([a, b, nm]) => [nm || a, L.paired(S[a], S[b])]));
  return { name: `${regime} ρ=${p.rho} σⱼ×${p.noiseSpread} T=${p.T}`.padEnd(30), f, rel, d, pick: { price: 100 * pick.price / N, ho: 100 * pick.ho / N } };
}

L.study({ S: 'S74', seed: 2026 }, () => L.mapWorlds(__filename, worlds, runWorld, jobs).then((rows) => {
  const P = console.log, n = (x, w) => x.toFixed(0).padStart(w), pm = (r, id) => L.pm(r.d[id], 100 / r.f);
  P(`J = 8, gamma noise, ${N} draws per world, balance switch on. MSE in % of the blend floor; Δ = fit − corrBS, paired ± 2 SE.`);
  P('world                          | corrBS | BLUP | price | held-out | price picks | held-out picks | Δ BLUP        | Δ price       | Δ held-out');
  for (const r of rows) P(`${r.name} |  ${n(r.rel.vc, 4)}  | ${n(r.rel.blup, 4)} | ${n(r.rel.price, 4)}  |   ${n(r.rel.ho, 4)}   |    ${n(r.pick.price, 3)}%     |      ${n(r.pick.ho, 3)}%     | ${pm(r, 'blup').padEnd(13)} | ${pm(r, 'price').padEnd(13)} | ${pm(r, 'ho')}`);
  P('\nWithout balancing (raw rates): corrBS, BLUP; Δ bal = balanced corrBS − raw corrBS; Δ BLUP raw = raw BLUP − raw corrBS.');
  for (const r of rows) P(`${r.name} | ${n(r.rel.rawVc, 4)} | ${n(r.rel.rawBlup, 4)} | Δ bal ${pm(r, 'vc').padEnd(13)} | Δ BLUP raw ${pm(r, 'rawBlup')}`);
  P('\nSummary (paired):');
  for (const [label, id] of [['balanced corrBS − raw corrBS: ', 'vc'], ['raw BLUP − raw corrBS:        ', 'rawBlup'], ['BLUP − corrBS:          ', 'blup'], ['price − corrBS:         ', 'price'], ['held-out − corrBS:      ', 'ho'],
    ['price − better of corrBS and BLUP (regret):    ', 'priceRegret'], ['held-out − better of corrBS and BLUP (regret): ', 'hoRegret']]) {
    const t = L.tally(rows.map((r) => ({ d: r.d[id], f: r.f })));
    P(`  ${label}worse in ${t.worse}, better in ${t.better}, even in ${t.even} of ${t.n}; mean ${t.mean.toFixed(1)}, range ${t.min.toFixed(1)} to ${t.max.toFixed(1)} points of the floor`);
  }
}));
