// Tests for app/layers.js: claim-size layers and bands (Findings 52–54), exact moments against simulation and the
// Lean statements checked numerically. Run: node --test app/layers.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const L = require('./layers.js');
const E = require('./engine.js');
const { close, sum, proved: provedSet } = require('./test-util.js');


test('Band moments add up to the Lomax moments', () => {
  for (const [alpha, s, cuts] of [[2.5, 10, [20, 100]], [4, 3, [1, 5]], [3.2, 1, [0.5, 2, 9]]]) {
    const st = L.bandStats(alpha, s, cuts), M = E.lomaxMoments(alpha);
    close(sum(st.map((b) => b.p)), 1, 1e-12, 'Σ p');
    close(sum(st.map((b) => b.m1)), s * M.m1, 1e-10, 'Σ E[Y; b]');
    close(sum(st.map((b) => b.m2)), s * s * M.m2, 1e-9, 'Σ E[Y²; b]');
  }
});

test('Layers and bands both add up to the claim; layer losses from band counts and losses', () => {
  const cuts = [20, 100], af = { layers: L.affine(cuts, 'layers'), bands: L.affine(cuts, 'bands') };
  for (const y of [3, 20, 57, 100, 640]) {
    const k = y < 20 ? 0 : y < 100 ? 1 : 2;
    for (const c of ['layers', 'bands']) { const { al, be } = af[c][k]; close(sum(al.map((a, i) => a + be[i] * y)), y, 1e-12, `${c} at ${y}`); }
    const lay = L.layerLosses(cuts, [k === 0 ? 1 : 0, k === 1 ? 1 : 0, k === 2 ? 1 : 0], [k === 0 ? y : 0, k === 1 ? y : 0, k === 2 ? y : 0]);
    assert.deepEqual(lay.map((x) => +x.toFixed(9)), [Math.min(y, 20), Math.min(Math.max(y - 20, 0), 80), Math.max(y - 100, 0)]);
  }
});

test('Cell covariance by simulation matches the closed form, for each count shock (LayerMoments.covariance_csum, covariance_csum_streams)', () => {
  const r = E.rng(11), n = 40000, w = 40, A = 1.2, B = 0.8;
  for (const shock of ['none', 'shared', 'band']) {
    const p = Object.assign({}, L.DEFAULTS, { shock, alpha: 4.5, theta: 6, cuts: [3, 8] });
    const th = L.cohortMoments(p, A, B, 'bands'), tc = L.countMoments(p, A, B), P = 3;
    const mx = new Array(P).fill(0), mxx = Array.from({ length: P }, () => new Array(P).fill(0));
    const mn = new Array(P).fill(0), mnn = Array.from({ length: P }, () => new Array(P).fill(0));
    for (let i = 0; i < n; i++) {
      const c = L.drawCell(p, A, B, w, r);
      for (let a = 0; a < P; a++) { mx[a] += c.L[a] / n; mn[a] += c.N[a] / n;
        for (let b = 0; b < P; b++) { mxx[a][b] += c.L[a] * c.L[b] / n; mnn[a][b] += c.N[a] * c.N[b] / n; } }
    }
    for (let a = 0; a < P; a++) {
      close(mx[a], th.m[a] * w, 0.03, `${shock}: mean loss band ${a}`);
      for (let b = a; b < P; b++) {
        const cov = mxx[a][b] - mx[a] * mx[b], ref = th.S[a][b] * w, scaleAB = Math.sqrt(th.S[a][a] * th.S[b][b]) * w;
        assert.ok(Math.abs(cov - ref) <= 0.06 * scaleAB, `${shock}: loss cov ${a}${b} ${cov} vs ${ref}`);
        const cn = mnn[a][b] - mn[a] * mn[b], rn = tc.S[a][b] * w, sn = Math.sqrt(tc.S[a][a] * tc.S[b][b]) * w;
        assert.ok(Math.abs(cn - rn) <= 0.05 * sn, `${shock}: count cov ${a}${b} ${cn} vs ${rn}`);
      }
    }
    if (shock !== 'shared') for (let a = 0; a < P; a++) for (let b = a + 1; b < P; b++) assert.equal(th.S[a][b], 0, 'disjoint bands, no shared shock: uncorrelated');
  }
});

test('Layer slices are positively correlated in every world (Finding 53)', () => {
  for (const shock of ['none', 'shared', 'band']) {
    const p = Object.assign({}, L.DEFAULTS, { shock });
    const S = L.cohortMoments(p, 1, 1, 'layers').S;
    for (let a = 0; a < 3; a++) for (let b = a + 1; b < 3; b++) assert.ok(S[a][b] > 0, `${shock} ${a}${b}`);
  }
});

test('The matrix blend is never worse than split or unsplit, in every world (Layers.matrix_le_split, matrix_le_unsplit)', () => {
  const r = E.rng(5);
  for (let k = 0; k < 12; k++) {
    const par = { alpha: 2.2 + 6 * r(), cvF: 0.6 * r(), cvS: 0.6 * r(), shock: ['none', 'shared', 'band'][k % 3], disp: 4 * r(),
      cuts: [2 + 10 * r(), 30 + 100 * r()], spread: 1.5 * r(), nLevels: 3000 };
    const w = L.makeWorld(par), fl = L.floors(w, L.exact(w));
    fl.matrix.per.forEach((m, j) => {
      assert.ok(m <= fl.split.per[j] * (1 + 1e-9), `split, cohort ${j}, ${JSON.stringify(par)}`);
      assert.ok(m <= fl.unsplit.per[j] * (1 + 1e-9), `unsplit, cohort ${j}`);
      assert.ok(fl.bandMatrix.per[j] <= fl.bandSplit.per[j] * (1 + 1e-9), `bands, cohort ${j}`);
    });
  }
});

test('Split and unsplit have no fixed order (Layers.split_lt_unsplit_example, unsplit_lt_split_example)', () => {
  const ratio = (par) => { const w = L.makeWorld(Object.assign({ nLevels: 4000 }, par)), fl = L.floors(w, L.exact(w)); return fl.split.mean / fl.unsplit.mean; };
  assert.ok(ratio({}) < 1, 'default world (heavy tail): split wins');
  assert.ok(ratio({ alpha: 8, cuts: [3, 8], shock: 'shared', disp: 5 }) > 1, 'light tail, shared shock: unsplit wins');
});

test('Band-count check: correlated only under a shared shock (Finding 54)', () => {
  const r = E.rng(3);
  for (const [shock, corr] of [['none', false], ['band', false], ['shared', true]]) {
    const w = L.makeWorld({ shock, J: 200, alpha: 4, cuts: [5, 15] }), f = L.fit(L.draw(w, r).data);
    assert.equal(f.counts.uncorrelated, !corr, `${shock}: ${f.counts.pairs.map((q) => q.r.toFixed(3))}`);
    if (shock === 'band') f.counts.disp.forEach((d) => assert.ok(d > 1.8, `overdispersed band ${d}`));
  }
});

test('Fits: equal to the floor\'s form; own and pool are the ends; the fitted matrix beats pool and own in the default world', () => {
  const w = L.makeWorld({}), { data } = L.draw(w, E.rng(1)), f = L.fit(data);
  f.z.unsplit.forEach((z) => assert.ok(z >= 0 && z <= 1));
  f.z.split.forEach((zs) => zs.forEach((z) => assert.ok(z >= 0 && z <= 1)));
  const s = L.simulate(w, 60, 2);
  assert.ok(s.matrix.mse < s.pool.mse && s.matrix.mse < s.own.mse);
  assert.ok(s.split.mse < s.unsplit.mse, 'heavy tail: split beats unsplit (S93 on LGPIF, MAE)');
});

test('Frequency × severity (Findings 71–72): factors in range, and the product beats BS on the totals under Poisson–gamma counts', () => {
  const w = L.makeWorld({}), { data } = L.draw(w, E.rng(3)), f = L.fit(data);
  f.freqSev.zF.forEach((z) => assert.ok(z >= 0 && z <= 1));
  f.freqSev.zY.forEach((z) => assert.ok(z >= 0 && z <= 1));
  f.freqSev.rates.forEach((x, j) => assert.ok(Math.abs(x - f.freqSev.phi[j] * f.freqSev.psi[j]) < 1e-12));
  // Poisson counts with a gamma frequency level (shock 'none') are conjugate: the ranking is a theorem for the known-moment
  // pricers; the fitted ones keep it by a margin of several standard errors (S119 world: 127 against 136 % of the joint blend).
  const wn = L.makeWorld({ shock: 'none' }), s = L.simulate(wn, 300, 7); // same draws for both fits, so a paired comparison
  assert.ok(s.freqSev.mse < 0.95 * s.unsplit.mse, `${s.freqSev.mse} vs ${s.unsplit.mse}`);
});

test('Exact error of the product against BS on the totals (Finding 71): Monte Carlo, never above 1, equality at cvY = cvF·σ', () => {
  const r = E.rng(11);
  for (const q of [{ lambda: 0.5, cvF: 0.8, W: 6, cvY: 0.6, sigma: 1.5 }, { lambda: 0.2, cvF: 1, W: 40, cvY: 0.4, sigma: 0.8 }]) {
    const ex = L.productMse(q), al = 1 / (q.cvF * q.cvF), be = al / q.lambda, k = q.sigma ** 2 / q.cvY ** 2, n0 = 200000;
    let sp = 0, st = 0;
    const tauF2 = al / be ** 2, lam = q.lambda, mu2 = 1 + q.cvY ** 2, tauP2 = (tauF2 + lam * lam) * mu2 - lam * lam, sN = lam * (q.sigma ** 2 + mu2) / q.W, zT = tauP2 / (tauP2 + sN);
    for (let i = 0; i < n0; i++) {
      const phi = r.gamma(al) / be, psi = 1 + q.cvY * r.normal(), n = r.poisson(phi * q.W);
      const T = n * psi + Math.sqrt(n) * q.sigma * r.normal();
      const ph = (al + n) / (be + q.W), zy = n / (n + k), ps = n > 0 ? 1 + zy * (T / n - 1) : 1;
      sp += (ph * ps - phi * psi) ** 2;
      st += (lam + zT * (T / q.W - lam) - phi * psi) ** 2; // the totals' BS with the known collective (mean λ)
    }
    assert.ok(Math.abs(sp / n0 / ex.product - 1) < 0.03, `product ${sp / n0} vs ${ex.product}`);
    assert.ok(Math.abs(st / n0 / ex.totals - 1) < 0.03, `totals ${st / n0} vs ${ex.totals}`);
    assert.ok(ex.ratio < 1 && ex.gap > 0);
  }
  let worst = 0;
  for (const lambda of [0.05, 0.2, 1]) for (const cvF of [0.05, 0.3, 1]) for (const W of [1, 20, 500]) for (const cvY of [0.05, 0.3, 1]) for (const sigma of [0.3, 1, 3])
    worst = Math.max(worst, L.productMse({ lambda, cvF, W, cvY, sigma }).ratio);
  assert.ok(worst <= 1 + 1e-9, `worst ratio ${worst}`);
  const eq = L.productMse({ lambda: 0.3, cvF: 0.7, W: 25, cvY: 0.7 * 1.2, sigma: 1.2 });
  assert.ok(Math.abs(eq.ratio - 1) < 1e-9 && Math.abs(eq.k - eq.alpha) < 1e-9, `${eq.ratio}`);
});

test('Every Lean name the card links is a proved declaration', () => {
  for (const k in L.LEAN) assert.ok(provedSet().has('Credibility.' + L.LEAN[k]), L.LEAN[k]);
});

test('Break-even, known moments: β is the floor gap between split and the matrix blend (Layers.diagonal_excess_pos)', () => {
  for (const par of [{}, { shock: 'shared', disp: 2 }, { alpha: 4, cuts: [5, 15], spread: 0 }]) {
    const w = L.makeWorld(Object.assign({ nLevels: 4000 }, par)), ex = L.exact(w), fl = L.floors(w, ex);
    const be = L.breakEvenMoments(ex.layers.Lam, ex.layers.S, w.w.map(sum), w.J, w.T);
    close(be.beta, fl.split.mean - fl.matrix.mean, 1e-8, `β ${JSON.stringify(par)}`);
    close(be.floor, fl.matrix.mean, 1e-8, 'floor');
    assert.ok(be.beta > 0 && be.q > 0, 'layer slices: split is biased');
    close(be.Jstar, 1 + (be.P + 1) * be.q / be.beta, 1e-12, 'J*');
    assert.equal(be.choice, w.J > be.Jstar ? 'matrix' : 'split');
  }
});

test('Break-even: a diagonal truth leaves split nothing to lose; J* does not move with J', () => {
  const Lam = [[2, 0, 0], [0, 1, 0], [0, 0, 0.5]], S = [[30, 0, 0], [0, 20, 0], [0, 0, 90]];
  const be = L.breakEvenMoments(Lam, S, [10, 20, 40], 30, 5);
  close(be.beta, 0, 1e-12, 'β'); assert.equal(be.choice, 'split'); assert.equal(be.Jstar, Infinity);
  const Sc = [[30, 12, 6], [12, 20, 8], [6, 8, 90]];
  const b1 = L.breakEvenMoments(Lam, Sc, [10, 20, 40], 10, 5), b2 = L.breakEvenMoments(Lam, Sc, [10, 20, 40], 1000, 5);
  close(b1.Jstar, b2.Jstar, 1e-12, 'J* free of J'); close(b1.beta, b2.beta, 1e-12, 'β free of J');
  assert.ok(b2.price < b1.price, 'the price falls with J');
  assert.equal(b1.choice, b1.J > b1.Jstar ? 'matrix' : 'split');
  assert.equal(b2.choice, 'matrix');
});

test('Break-even: the first-order price matches the fitted matrix blend\'s excess at large J (normal cells, Layers.integral_plugInPrice_closed)', () => {
  // Balanced, normal levels and cells (κ = 0); the fit's own Λ̂ = B − Ŝ/T (projected) and Ŝ; Finding 63: within 2 % at J = 400.
  const P = 3, J = 400, T = 5, R = 150, r = E.rng(63);
  const Lam = [[4, 1, 0.5], [1, 2, 0.3], [0.5, 0.3, 1]], Sc = [[20, 8, 3], [8, 12, 4], [3, 4, 30]];
  const chol = (A) => { const n = A.length, Lc = A.map(() => new Array(n).fill(0));
    for (let i = 0; i < n; i++) for (let k = 0; k <= i; k++) { let x = A[i][k]; for (let m = 0; m < k; m++) x -= Lc[i][m] * Lc[k][m]; Lc[i][k] = i === k ? Math.sqrt(x) : x / Lc[k][k]; } return Lc; };
  const cL = chol(Lam), cS = chol(Sc), nrm = () => Math.sqrt(-2 * Math.log(r())) * Math.cos(2 * Math.PI * r());
  const draw = (C) => { const z = [nrm(), nrm(), nrm()]; return C.map((row) => sum(row.map((x, k) => x * z[k]))); };
  const be = L.breakEvenMoments(Lam, Sc, new Array(J).fill(T), J, T);
  // excess of Ẑ for the total: wᵀGw, w = (Ẑ − Z*)ᵀ1, G = Λ + S/T
  const G = Lam.map((row, i) => row.map((x, k) => x + Sc[i][k] / T)), solve = (A, b) => E.solve(A, b);
  const Gi = [0, 1, 2].map((k) => solve(G, [0, 1, 2].map((i) => (i === k ? 1 : 0)))); // columns of G⁻¹ (symmetric)
  const Zs = Lam.map((row) => [0, 1, 2].map((k) => sum(row.map((x, i) => x * Gi[k][i]))));
  let m = 0;
  for (let rep = 0; rep < R; rep++) {
    const X = [], v = [];
    for (let j = 0; j < J; j++) { const mu = draw(cL); X.push(Array.from({ length: T }, () => draw(cS).map((e, k) => mu[k] + e))); v.push(new Array(T).fill(1)); }
    const fit = L.mbs(X, v), Gh = fit.Lam.map((row, i) => row.map((x, k) => x + fit.S[i][k] / T));
    const Ghi = [0, 1, 2].map((k) => solve(Gh, [0, 1, 2].map((i) => (i === k ? 1 : 0))));
    const Zh = fit.Lam.map((row) => [0, 1, 2].map((k) => sum(row.map((x, i) => x * Ghi[k][i]))));
    const w = [0, 1, 2].map((k) => sum([0, 1, 2].map((i) => Zh[i][k] - Zs[i][k])));
    m += sum(w.map((x, i) => x * sum(G[i].map((y, k) => y * w[k])))) / R;
  }
  assert.ok(Math.abs(m / be.price - 1) < 0.15, `MC excess ${m} vs first-order price ${be.price}`);
});

test('Break-even from a data set alone: same as from its fitted moments', () => {
  const w = L.makeWorld({}), f = L.fit(L.draw(w, E.rng(4)).data), be = L.breakEven(f);
  const ref = L.breakEvenMoments(f.layers.Lam, f.layers.S, f.layers.wt, w.J, w.T);
  assert.equal(be.T, w.T); close(be.Jstar, ref.Jstar, 1e-12, 'J*');
  assert.ok(['matrix', 'split'].includes(be.choice));
});

test('Zero-inflated policies: cell covariance matches the closed form (shared shock d = λAπ/(1 − π)), and E Z = w(π + (1 − π)e^{−λA/(1 − π)})', () => {
  const r = E.rng(17), n = 30000, w = 40, A = 1.3, B = 0.9;
  const p = Object.assign({}, L.DEFAULTS, { pi: 0.6, lambda: 0.3, alpha: 4.5, theta: 6, cuts: [3, 8] });
  const th = L.cohortMoments(p, A, B, 'bands'), tc = L.countMoments(p, A, B), P = 3;
  const mx = new Array(P).fill(0), mxx = Array.from({ length: P }, () => new Array(P).fill(0)), mn = new Array(P).fill(0), mnn = Array.from({ length: P }, () => new Array(P).fill(0));
  let mz = 0;
  for (let i = 0; i < n; i++) {
    const c = L.drawCell(p, A, B, w, r);
    mz += c.Z / n;
    for (let a = 0; a < P; a++) { mx[a] += c.L[a] / n; mn[a] += c.N[a] / n;
      for (let b = 0; b < P; b++) { mxx[a][b] += c.L[a] * c.L[b] / n; mnn[a][b] += c.N[a] * c.N[b] / n; } }
  }
  const rate = p.lambda * A / (1 - p.pi);
  close(mz, w * (p.pi + (1 - p.pi) * Math.exp(-rate)), 0.01, 'E Z');
  for (let a = 0; a < P; a++) {
    close(mx[a], th.m[a] * w, 0.03, `mean loss band ${a}`);
    for (let b = a; b < P; b++) {
      const cov = mxx[a][b] - mx[a] * mx[b], ref = th.S[a][b] * w, sc = Math.sqrt(th.S[a][a] * th.S[b][b]) * w;
      assert.ok(Math.abs(cov - ref) <= 0.06 * sc, `loss cov ${a}${b} ${cov} vs ${ref}`);
      const cn = mnn[a][b] - mn[a] * mn[b], rn = tc.S[a][b] * w, sn = Math.sqrt(tc.S[a][a] * tc.S[b][b]) * w;
      assert.ok(Math.abs(cn - rn) <= 0.05 * sn, `count cov ${a}${b} ${cn} vs ${rn}`);
    }
  }
  assert.ok(tc.S[0][1] > 0, 'zero inflation correlates the bands like a shared shock');
  const wz = L.makeWorld(L.ZI_WORLD), { data } = L.draw(wz, E.rng(4));
  assert.ok(data.Z && data.Z.every((row, j) => row.every((z, t) => Number.isInteger(z) && z >= 0 && z <= data.w[j][t])), 'Z in [0, policies]');
  assert.ok(!L.draw(L.makeWorld({}), E.rng(4)).data.Z, 'no Z without zero inflation');
});

// S120 (Finding 72): the span pricer with coefficients from held-out years. Paired errors over the same draws.
function spanVsProduct(params, n, seed) {
  const w = L.makeWorld(params), r = E.rng(seed), W = w.w.map(sum), Wall = sum(W), d = [], tot = [];
  for (let k = 0; k < n; k++) {
    const { level, data } = L.draw(w, r), f = L.fit(data), sp = L.spanFit(data);
    const err = (p) => sum(p.map((x, j) => W[j] * (x - level[j]) ** 2)) / Wall;
    d.push(err(sp.rates) - err(f.rates.freqSev)); tot.push(err(f.rates.unsplit));
  }
  const m = sum(d) / n, se = Math.sqrt(Math.max(sum(d.map((x) => x * x)) / n - m * m, 0) / n);
  return { m, se, tot: sum(tot) / n };
}

test('Span pricer (S120): coefficients in the span by construction; ties the product within 2 SE in the default world', () => {
  const w = L.makeWorld({}), { data } = L.draw(w, E.rng(9)), sp = L.spanFit(data), f = L.fit(data);
  const R = L.spanRegressors(data);
  assert.deepEqual(R.names, ['1', 'totals', 'product']);
  sp.rates.forEach((x, j) => close(x, f.rates.unsplit[j] + sp.coef[0] * (f.rates.freqSev[j] - f.rates.unsplit[j]), 1e-9, 'totals + α(product − totals)'));
  const s = spanVsProduct({}, 150, 31);
  assert.ok(Math.abs(s.m) <= 2 * s.se + 1e-3 * s.tot, `span − product ${s.m} ± ${s.se}`);
});

test('Span pricer (S120, Finding 72): in the zero-inflated world its fitted coefficients make it lose to the product', () => {
  // With the best coefficients the span can't lose (FreqSev.span_le_split_and_totals); fitted from a portfolio it does,
  // by several standard errors: a few extreme cohorts drive the coefficients (the forecast-combination puzzle, §10u).
  const s = spanVsProduct(L.ZI_WORLD, 100, 101);
  assert.ok(s.m > 2 * s.se, `span − product ${s.m} ± ${s.se}`);
});

test('projectPSDNoise (opt-in, Finding 200): PSD result, unchanged when already PSD, the Frobenius one in unit noise', () => {
  const E = require('./engine.js');
  const A = [[1, 2], [2, 1]], S = [[4, 1], [1, 2]], I = [[1, 0], [0, 1]];
  const P = E.projectPSDNoise(A, S);
  assert.equal(P.clipped, 1);
  assert.ok(E.eigenSym(P.P).values[0] > -1e-12);
  E.projectPSDNoise(A, I).P.forEach((r, i) => r.forEach((x, j) => assert.ok(Math.abs(x - E.projectPSD(A).P[i][j]) < 1e-12)));
  const B = [[2, 1], [1, 2]];
  assert.deepEqual(E.projectPSDNoise(B, S).P, B);
  assert.deepEqual(E.projectPSDNoise(A, [[1, 1], [1, 1]]).P, E.projectPSD(A).P, 'singular noise: Frobenius');
});
