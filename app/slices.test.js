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
