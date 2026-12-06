// Tests for app/slices.js: fit each Development slice alone, per cover or jointly (Finding 83).
// Run: node --test app/slices.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const SL = require('./slices.js');
const D = require('./development.js');
const L = require('./layers.js');
const E = require('./engine.js');
const { close, sum } = require('./test-util.js');

const P = SL.P, ones = new Array(P).fill(1);
const diagM = (v) => v.map((x, i) => v.map((_, k) => (i === k ? x : 0)));
const mv = (A, v) => A.map((r) => sum(r.map((x, i) => x * v[i])));
const chol = (A) => { const n = A.length, C = A.map(() => new Array(n).fill(0));
  for (let i = 0; i < n; i++) for (let k = 0; k <= i; k++) { let x = A[i][k]; for (let m = 0; m < k; m++) x -= C[i][m] * C[k][m]; C[i][k] = i === k ? Math.sqrt(x) : x / C[k][k]; } return C; };
/** A generic positive definite 9 × 9 table (all slices correlated, across covers too). */
function genericLam(r) {
  const B = Array.from({ length: P }, () => Array.from({ length: P }, () => r.normal()));
  return B.map((x, i) => B.map((y, k) => sum(x.map((v, t) => v * y[t])) / P + (i === k ? 0.5 : 0)));
}

test('The chain-ladder ultimate is the volume-weighted mean of the increments\' estimates (the BS cohort mean)', () => {
  const w = D.makeWorld({ S: 10 }), data = D.draw(w, E.rng(2)), f = SL.fit(data), sl = D.aggregate(data, 'coverLayer');
  for (const k of [0, 4, 8]) {
    const Pk = D.fitPattern(sl[k].tri).P;
    for (const j of [0, 3, 9]) {
      const n = 10 - j, dp = (t) => Pk[t] - (t ? Pk[t - 1] : 0), dx = (t) => sl[k].tri[j][t] - (t ? sl[k].tri[j][t - 1] : 0);
      const mean = sum(Array.from({ length: n }, (_, t) => dx(t))) / sum(Array.from({ length: n }, (_, t) => w.w[j] * dp(t)));
      close(f.y[j][k], mean, 1e-10, `slice ${k}, month ${j}`);
      close(f.y[j][k], sl[k].tri[j][n - 1] / (w.w[j] * Pk[n - 1]), 1e-10, 'x/(wp)');
    }
  }
});

test('True moments: a cover\'s layers share the level (rank one per cover, nothing across covers); noise grows as the month is younger', () => {
  const mom = SL.trueMoments(D.makeWorld({ levelSd: 0.2 })), v = Math.exp(0.04) - 1;
  close(mom.Lam[0][1], v * mom.m[0] * mom.m[1], 1e-12, 'within cover');
  assert.equal(mom.Lam[0][3], 0);
  close(mom.Lam[3][4] ** 2, mom.Lam[3][3] * mom.Lam[4][4], 1e-12, 'rank one');
  for (let k = 0; k < P; k++) { close(mom.p[0][k], 1, 1e-12, 'oldest month complete'); assert.ok(mom.Sbar[17][k][k] > mom.Sbar[0][k][k]); }
  close(sum(mom.pi), 1, 1e-12, 'Σπ = 1');
});

test('Given the pattern, Λ̂ and σ̂² are unbiased (mean over draws)', () => {
  const w = D.makeWorld({ S: 12 }), mom = SL.trueMoments(w), r = E.rng(5), n = 1200;
  const Lm = mom.Lam.map((x) => x.map(() => 0)), s2 = mom.sigma2.map(() => 0);
  for (let d = 0; d < n; d++) {
    const f = SL.fit(D.draw(w, r, { counts: false }), { p: mom.p });
    f.LamRaw.forEach((row, i) => row.forEach((x, k) => { Lm[i][k] += x / n; })); f.sigma2.forEach((x, k) => { s2[k] += x / n; });
  }
  for (let k = 0; k < P; k++) { close(Lm[k][k] / mom.Lam[k][k], 1, 0.06, `Λ̂ ${k}${k}`); close(s2[k] / mom.sigma2[k], 1, 0.02, `σ̂² ${k}`); }
  close(Lm[0][2] / mom.Lam[0][2], 1, 0.06, 'Λ̂ 02');
  assert.ok(Math.abs(Lm[0][3]) < 0.05 * mom.Lam[0][0], 'Λ̂ across covers ≈ 0');
});

test('Balanced cohorts: the between price is Finding 63\'s (P + 1)q/(J − 1), and the noise price vanishes with n_S', () => {
  const r = E.rng(7), Lam = genericLam(r), J = 25, Sb = diagM(Array.from({ length: P }, (_, k) => 0.3 + 0.1 * k));
  const mom = { Lam, w: new Array(J).fill(1), p: Array.from({ length: J }, () => ones.slice()), Sbar: new Array(J).fill(Sb), sigma2: Sb.map((x, k) => x[k]), nS: Infinity };
  mom.pi = SL.cohortWeights(mom.w, mom.p);
  const G = Lam.map((x, i) => x.map((y, k) => y + Sb[i][k])), Sa = mv(Sb, ones), q = sum(Sa.map((x, i) => x * E.solve(G, Sa)[i]));
  const rk = SL.risk(mom, 'joint');
  close(rk.between, (P + 1) * q / (J - 1), 1e-9, 'between');
  assert.equal(rk.noise, 0);
  const be = L.breakEvenMoments(Lam, mom.Sbar, mom.w, J, null, null, { nS: Infinity });
  close(be.price, rk.price, 1e-9, 'Layers.breakEvenMoments with per-cohort S̄ⱼ agrees');
});

/** A heterogeneous design: generic Λ (correlated across covers too), unequal volumes and maturities, known noise. */
function hetMom(J, seed) {
  const r = E.rng(seed), Lam = genericLam(r), sig = Array.from({ length: P }, (_, k) => 0.5 + 0.15 * k);
  const w = Array.from({ length: J }, (_, j) => 1 + 2 * (j % 5)), p = Array.from({ length: J }, (_, j) => ones.map((_, k) => 0.3 + 0.7 * ((j + k) % 4) / 3));
  const Sbar = w.map((x, j) => diagM(sig.map((s, k) => s / (x * p[j][k]))));
  return { Lam, w, p, Sbar, sigma2: sig, nS: Infinity, pi: SL.cohortWeights(w, p), G: Sbar.map((Sb) => Lam.map((x, i) => x.map((y, k) => y + Sb[i][k]))) };
}

test('Heterogeneous noise: the price\'s second moment of the masked ΔΛ·u is exact (Isserlis), for each fit', () => {
  const J = 30, mom = hetMom(J, 82), cG = mom.G.map(chol), c = sum(mom.pi.map((x) => x * (1 - x))), R = 4000, r = E.rng(3), i = 0;
  const EA = mom.Lam.map((_, a) => mom.Lam.map((__, b) => sum(mom.G.map((Gl, l) => mom.pi[l] * (1 - mom.pi[l]) * Gl[a][b]))));
  const ds = Array.from({ length: R }, () => cG.map((C) => mv(C, ones.map(() => r.normal()))));
  for (const f of SL.FITS) {
    const blocks = SL.BLOCKS[f.id], bo = []; blocks.forEach((ix, b) => ix.forEach((k) => { bo[k] = b; }));
    const H = diagM(ones.map(() => 0));
    for (const ix of blocks) { const Gb = ix.map((a) => ix.map((b) => mom.G[i][a][b])); ix.forEach((a, x) => ix.forEach((b, y) => { H[a][b] = E.solve(Gb, ix.map((_, t) => (t === y ? 1 : 0)))[x]; })); }
    const HG = H.map((row) => ones.map((_, k) => sum(row.map((x, t) => x * mom.G[i][t][k])))), M = HG.map((row) => ones.map((_, k) => sum(row.map((x, t) => x * H[t][k]))));
    const u = mv(H, mv(mom.Sbar[i].map((row, a) => row.map((v, b) => (bo[a] === bo[b] ? v : 0))), ones));
    let acc = 0;
    for (const d of ds) {
      const db = ones.map((_, k) => sum(d.map((x, l) => mom.pi[l] * x[k]))), A = diagM(ones.map(() => 0));
      d.forEach((x, l) => { const e = x.map((v, k) => v - db[k]); for (let a = 0; a < P; a++) for (let b = 0; b < P; b++) A[a][b] += mom.pi[l] * e[a] * e[b]; });
      const om = ones.map((_, a) => sum(ones.map((__, b) => (bo[a] === bo[b] ? (A[a][b] - EA[a][b]) / c * u[b] : 0))));
      acc += sum(om.map((x, a) => x * mv(M, om)[a])) / R;
    }
    close(acc / SL.risk(mom, f.id).per[i].between, 1, 0.06, `${f.id}: sampled vs formula`);
  }
});

test('Heterogeneous noise: the first-order price matches the Monte Carlo excess of the raw joint plug-in at large J (normal)', () => {
  const J = 800, R = 30, mom = hetMom(J, 82), cL = chol(mom.Lam), Wall = sum(mom.w), r = E.rng(4);
  const pred = SL.risk(mom, 'joint'), Zs = mom.Sbar.map((Sb) => SL.blockZ(mom.Lam, Sb, SL.BLOCKS.joint, false));
  let m = 0;
  for (let rep = 0; rep < R; rep++) {
    const y = mom.Sbar.map((Sb) => { const th = mv(cL, ones.map(() => r.normal())); return th.map((x, k) => x + Math.sqrt(Sb[k][k]) * r.normal()); });
    const Lh = SL.lamHat(y, mom.Sbar, mom.pi);
    for (let i = 0; i < J; i++) {
      const Zh = SL.blockZ(Lh, mom.Sbar[i], SL.BLOCKS.joint, false), om = ones.map((_, k) => sum(ones.map((__, t) => Zh[t][k] - Zs[i][t][k])));
      m += mom.w[i] / Wall * sum(om.map((x, t) => x * mv(mom.G[i], om)[t])) / R;
    }
  }
  if (process.env.SHOW) console.log('joint', m / pred.price);
  close(m / pred.price, 1, 0.15, 'MC excess vs first-order price');
});

test('Known moments in this world: per cover is the joint BLUP (Λ block-diagonal, S̄ diagonal); split is biased; no shock leaves no bias', () => {
  const v = SL.verdict(SL.trueMoments(D.makeWorld({})));
  close(v.fits.cover.err, v.fits.joint.err, 1e-9, 'cover = joint with known moments');
  assert.ok(v.beta.joint > 0 && v.fits.cover.price < v.fits.joint.price, 'per cover pays less for the same floor');
  assert.equal(v.best, 'cover');
  const v0 = SL.verdict(SL.trueMoments(D.makeWorld({ levelSd: 0 })));
  assert.equal(v0.Jstar.joint, Infinity); assert.equal(v0.best, 'split');
});

test('Sweep: split wins at a tiny level spread, per cover beyond it; the Monte Carlo ranks the fits the same way on both sides', () => {
  const sw = SL.sweep(D.DEFAULTS, [0.01, 0.1]);
  assert.equal(sw[0].best, 'split'); assert.equal(sw[1].best, 'cover');
  for (const [sd, lo, hi] of [[0.02, 'split', 'cover'], [0.1, 'cover', 'split']]) {
    const s = SL.simulate(D.makeWorld({ levelSd: sd }), 200, 11);
    assert.ok(s[lo].mse < s[hi].mse, `levelSd ${sd}: ${lo} ${s[lo].mse} vs ${hi} ${s[hi].mse}`);
  }
});

test('Default world: predicted error of each fit within 15 % of the Monte Carlo (fitted pattern and collective included)', () => {
  const w = D.makeWorld({}), v = SL.verdict(SL.trueMoments(w)), s = SL.simulate(w, 200, 1);
  for (const f of SL.FITS) close(s[f.id].mse / v.fits[f.id].risk, 1, 0.15, f.id);
});

test('Layers.breakEvenMoments: a list of S/Wⱼ gives exactly the matrix path (Layers results unchanged)', () => {
  const Lam = [[2, 0.5, 0.1], [0.5, 1, 0.2], [0.1, 0.2, 0.5]], S = [[30, 12, 6], [12, 20, 8], [6, 8, 90]], W = [10, 20, 40, 15];
  const a = L.breakEvenMoments(Lam, S, W, 4, 5), b = L.breakEvenMoments(Lam, W.map((x) => S.map((r) => r.map((y) => y / x))), W, 4, 5);
  for (const k of ['beta', 'q', 'price', 'floor', 'Jstar']) close(b[k], a[k], 1e-8, k); // the 1e-12 ridge scales with the largest S̄ⱼ
  const c = L.breakEvenMoments(Lam, S, W, 4, null, null, { nS: 16 });
  close(c.price, a.price, 1e-12, 'nS = J(T − 1)');
});

// ---------- noise correlated across a cover's layers (claims hit several layers at once; Finding 83's follow-up)

test('Per-pair count: Finding 59\'s counterexample (volumes (1, 1) and (1, 4): 0.9, not T − 1 = 1)', () => {
  const row = (a, b) => [a, b].concat(new Array(P - 2).fill(1)), Sig = diagM(ones);
  const sc = SL.sigmaCov(Sig, [[row(1, 1), row(1, 4)]], [1], [[0, 0], [0, 1]]);
  close(sc.N[0], 1, 1e-12, 'diagonal: n − 1'); close(sc.N[1], 0.9, 1e-12, 'cross: T − 2 + R²/(VₐVᵦ)');
});

test('Correlated noise: σ̂ (variances and a cover\'s covariances) unbiased given the pattern; Cov(σ̂) exact; S̄ has the cross terms', () => {
  const w = D.makeWorld({ S: 12, noiseRho: 0.5 }), mom = SL.trueMoments(w), r = E.rng(5), n = 1500, pairs = mom.sigCov.pairs;
  assert.equal(pairs.length, 18);
  close(mom.Sbar[3][0][1], mom.Sig[0][1] * sum(mom.dp[3].map((x) => Math.sqrt(x[0] * x[1]))) / (w.w[3] * mom.p[3][0] * mom.p[3][1]), 1e-12, 'S̄ cross term');
  assert.equal(mom.Sbar[3][0][3], 0, 'none across covers');
  close(mom.sigCov.C[0][0], 2 * mom.Sig[0][0] ** 2 / mom.nS, 1e-9, 'diagonal: 2σ⁴/n_S');
  const xs = [];
  for (let d = 0; d < n; d++) { const f = SL.fit(D.draw(w, r, { counts: false }), { p: mom.p }); xs.push(pairs.map(([a, b]) => f.Sig[a][b])); }
  const mean = pairs.map((_, q) => sum(xs.map((x) => x[q])) / n);
  pairs.forEach(([a, b], q) => close(mean[q] / mom.Sig[a][b], 1, 0.02, `σ̂ ${a}${b}`));
  const cv = (q, q2) => sum(xs.map((x) => (x[q] - mean[q]) * (x[q2] - mean[q2]))) / (n - 1), ix = (a, b) => pairs.findIndex((x) => x[0] === a && x[1] === b);
  for (const [q, q2] of [[ix(0, 1), ix(0, 1)], [ix(0, 0), ix(0, 1)], [ix(3, 4), ix(4, 4)], [ix(6, 7), ix(6, 8)]]) close(cv(q, q2) / mom.sigCov.C[q][q2], 1, 0.12, `Cov(σ̂) ${pairs[q]} ${pairs[q2]}`);
});

test('Correlated noise: the price\'s noise term matches the Monte Carlo excess from σ̂ alone (via S̄ and Λ̂\'s correction), each fit', () => {
  const w = D.makeWorld({ S: 12, noiseRho: 0.5 }), mom = SL.trueMoments(w), r = E.rng(6), n = 600, Wall = sum(w.w), c = sum(mom.pi.map((x) => x * (1 - x)));
  const ex = { split: 0, cover: 0, joint: 0 };
  const Z0 = {}; for (const id in ex) Z0[id] = mom.Sbar.map((Sb) => SL.blockZ(mom.Lam, Sb, SL.BLOCKS[id], false));
  for (let d = 0; d < n; d++) {
    const f = SL.fit(D.draw(w, r, { counts: false }), { p: mom.p });
    const Lh = mom.Lam.map((row, a) => row.map((x, b) => x - sum(mom.pi.map((p, j) => p * (1 - p) * (f.Sbar[j][a][b] - mom.Sbar[j][a][b]))) / c));
    for (const id in ex) w.w.forEach((wi, i) => {
      const Z1 = SL.blockZ(Lh, f.Sbar[i], SL.BLOCKS[id], false), G = mom.Lam.map((row, a) => row.map((x, b) => x + mom.Sbar[i][a][b]));
      const om = ones.map((_, k) => sum(ones.map((__, t) => Z1[t][k] - Z0[id][i][t][k])));
      ex[id] += wi / Wall * sum(om.map((x, a) => x * mv(G, om)[a])) / n;
    });
  }
  for (const id in ex) close(ex[id] / SL.risk(mom, id).noise, 1, 0.12, id);
});

test('Correlated noise (ρ = 0.8): the prediction holds for split and per cover, and ignoring the cross terms costs (Monte Carlo)', () => {
  const w = D.makeWorld({ noiseRho: 0.8 }), v = SL.verdict(SL.trueMoments(w)), s = SL.simulate(w, 200, 1), sn = SL.simulate(w, 200, 1, null, { fit: { cross: 'none' } });
  for (const id of ['split', 'cover']) close(s[id].mse / v.fits[id].risk, 1, 0.15, id);
  assert.ok(s.cover.mse < 0.8 * sn.cover.mse, `per cover: ${s.cover.mse} with cross terms vs ${sn.cover.mse} without`);
  assert.ok(Math.abs(s.split.mse - sn.split.mse) < 1e-12, 'split never uses them');
});

test('Coupled draw (incurred from claim counts): the fit runs; its within-month S̄ misses the persistent claim noise, so all three fits stay near the chain ladder', () => {
  const w = D.makeWorld({}), s = SL.simulate(w, 40, 3, null, { draw: { coupled: true } });
  for (const id of ['split', 'cover', 'joint']) { assert.ok(Number.isFinite(s[id].mse)); assert.ok(s[id].mse > 0.5 * s.own.mse && s.pool.mse < 0.2 * s[id].mse, id); }
});

// ---------- noise that persists across a month's development months (coupled draw; Finding 85)

test('Persistence statistic: ≈ N(0, 1) pooled over slices when increments are independent (ρ = 0 and 0.8), large on the coupled draw', () => {
  const r = E.rng(21), n = 150;
  for (const wp of [{}, { noiseRho: 0.8 }]) {
    const w = D.makeWorld(wp), z = Array.from({ length: n }, () => SL.fit(D.draw(w, r, { counts: false })).persistZ);
    const m = sum(z) / n, sd = Math.sqrt(sum(z.map((x) => (x - m) ** 2)) / (n - 1));
    assert.ok(Math.abs(m) < 0.3 && Math.abs(sd - 1) < 0.25, `${JSON.stringify(wp)}: mean ${m}, sd ${sd}`);
  }
  const w = D.makeWorld({}), z = Array.from({ length: 30 }, () => SL.fit(D.draw(w, r, { coupled: true })).persistZ);
  assert.ok(z.every((x) => x > 2), `coupled: min z ${Math.min(...z)}`);
});

test('Coupled draw: the across-month noise sees what the within-month σ̂ misses (fitted S̄ against the actual Var(yⱼₖ − θⱼₖ), true pattern)', () => {
  const w = D.makeWorld({}), mom = SL.trueMoments(w), r = E.rng(22), n = 150, S = w.S;
  const act = Array.from({ length: S }, () => new Array(P).fill(0)), fw = act.map((x) => x.slice()), fa = act.map((x) => x.slice());
  for (let d = 0; d < n; d++) {
    const data = D.draw(w, r, { coupled: true }), f = SL.fit(data, { p: mom.p }), g = SL.fit(data, { p: mom.p, noise: 'auto' }), th = SL.theta(data, mom.m);
    assert.ok(g.useAcross);
    for (let j = 0; j < S; j++) for (let k = 0; k < P; k++) { act[j][k] += (f.y[j][k] - th[j][k]) ** 2 / n; fw[j][k] += f.Sbar[j][k][k] / n; fa[j][k] += g.Sbar[j][k][k] / n; }
  }
  const rw = [], ra = [];
  for (let j = 0; j < S; j++) for (let k = 0; k < P; k++) { rw.push(fw[j][k] / act[j][k]); ra.push(fa[j][k] / act[j][k]); }
  ra.sort((a, b) => a - b);
  assert.ok(Math.max(...rw) < 0.2, `within: at most ${Math.max(...rw)} of the actual`);
  assert.ok(ra[Math.floor(ra.length / 2)] > 0.6 && ra[Math.floor(ra.length / 2)] < 1.6, `across: median ${ra[ra.length >> 1]}`);
  assert.ok(ra[0] > 0.2 && ra[ra.length - 1] < 5, `across: range ${ra[0]} – ${ra[ra.length - 1]}`);
});

test('Coupled draw: with noise \'auto\' the three fits beat the chain ladder by far (Cape Cod still best); on the default draw \'auto\' costs little', () => {
  const wc = D.makeWorld({}), a = SL.simulate(wc, 60, 3, null, { draw: { coupled: true }, fit: { noise: 'auto' } });
  for (const id of ['split', 'cover', 'joint']) assert.ok(a[id].mse < 0.15 * a.own.mse && a.pool.mse < a[id].mse, `${id}: ${a[id].mse} vs CL ${a.own.mse}, CC ${a.pool.mse}`);
  const s0 = SL.simulate(wc, 100, 1), s1 = SL.simulate(wc, 100, 1, null, { fit: { noise: 'auto' } });
  for (const id of ['split', 'cover', 'joint']) assert.ok(s1[id].mse < 1.15 * s0[id].mse, `default draw, ${id}: auto ${s1[id].mse} vs within ${s0[id].mse}`);
});
