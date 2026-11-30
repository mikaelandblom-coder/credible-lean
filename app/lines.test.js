// Tests for app/lines.js: cohort trend lines (level + slope per cohort), the residual moments, the corrected Λ̂,
// the joint best predictor and its forecast error, checked against the Lean statements numerically.
// Run: node --test app/lines.test.js
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const path = require('node:path');
const { execFileSync } = require('node:child_process');
const L = require('./lines.js');
const E = require('./engine.js');

const close = (a, b, tol, msg) =>
  assert.ok(Math.abs(a - b) <= tol * Math.max(1, Math.abs(a), Math.abs(b)), `${msg}: ${a} vs ${b}`);
const sum = (a) => a.reduce((s, x) => s + x, 0);

test('Each cohort’s line is its weighted least-squares fit; the hat matrix has trace 2 and kills the design', () => {
  const w = L.makeWorld({ volNoise: 0.4 }), { data } = L.draw(w, E.rng(3)), ls = L.lines(data), { u } = L.timeAxis(data.w);
  close(sum(u.map((x, t) => x * sum(data.w.map((r) => r[t])))), 0, 1e-9, 'u centred on the portfolio’s exposure');
  ls.forEach((l, j) => {
    const wj = data.w[j];
    close(sum(l.e.map((e, t) => e * Math.sqrt(wj[t]))), 0, 1e-9, 'Σ wₜ rₜ = 0');
    close(sum(l.e.map((e, t) => e * Math.sqrt(wj[t]) * u[t])), 0, 1e-9, 'Σ wₜ uₜ rₜ = 0');
    close(sum(l.P.map((r, t) => r[t])), 2, 1e-9, 'tr P = p');
    l.G.forEach((g, k) => { close(sum(g), k === 0 ? 1 : 0, 1e-9, 'G·1'); close(sum(g.map((x, t) => x * u[t])), k === 1 ? 1 : 0, 1e-9, 'G·u'); });
  });
});

test('ŝ², ρ̂ŝ² (SUR divisors) and the corrected Λ̂ are unbiased for unequal shapes and year shocks; ignoring the shocks biases Λ̂ down', () => {
  const w = L.makeWorld({ J: 12, T: 5, volNoise: 0.5, rho: 0.4, rAB: 0.5 }), r = E.rng(11), n = 3000;
  let s2 = 0, rs = 0; const Lc = [[0, 0], [0, 0]], Lu = [[0, 0], [0, 0]];
  for (let k = 0; k < n; k++) {
    const { data } = L.draw(w, r), ls = L.lines(data), nm = L.noiseMoments(ls);
    s2 += nm.s2 / n; rs += nm.rhoS2 / n;
    const c = L.lambdaHat(ls, L.noiseN(ls, data.w, nm.s2, nm.rhoS2, true)).Lh, u = L.lambdaHat(ls, L.noiseN(ls, data.w, nm.s2, nm.rhoS2, false)).Lh;
    for (let a = 0; a < 2; a++) for (let b = 0; b < 2; b++) { Lc[a][b] += c[a][b] / n; Lu[a][b] += u[a][b] / n; }
  }
  close(s2, w.sigma2, 0.02, 'E ŝ² = σ² (unbiasedMean_s2Pool)');
  assert.ok(Math.abs(rs - w.rho * w.sigma2) < 0.02, `E ρ̂ŝ² = ρσ² (unbiasedMean_rhoS2Pool): ${rs}`);
  assert.ok(Math.abs(Lc[0][0] / w.Lam[0][0] - 1) < 0.06, `level variance corrected ${Lc[0][0]} vs ${w.Lam[0][0]} (integral_correctedLambda_pooled)`);
  assert.ok(Math.abs(Lc[1][1] / w.Lam[1][1] - 1) < 0.25, `slope variance corrected ${Lc[1][1]} vs ${w.Lam[1][1]}`);
  assert.ok(Lu[0][0] < Lc[0][0] && Lu[1][1] < 0.5 * w.Lam[1][1], `shocks ignored: Λ̂ biased down, most for the slope (S67): ${Lu[0][0]}, ${Lu[1][1]}`);
});

test('Joint best predictor: unbiased weights, forecast error cᵀMc is the minimum and matches the simulation', () => {
  const w = L.makeWorld({ J: 8, T: 5, rho: 0.3, rAB: 0.6, volNoise: 0.3 }), r = E.rng(5);
  const { data } = L.draw(w, r), o = L.oracle(w, data), ls = L.lines(data), J = ls.length, c = [1, ls[0].uNext];
  const N = L.noiseN(ls, data.w, w.sigma2, w.rho * w.sigma2, true), K = [];
  for (let j = 0; j < J; j++) for (let k = 0; k < 2; k++) K.push(Array.from({ length: 2 * J }, (_, b) => N[j][b >> 1][k][b & 1] + (j === b >> 1 ? w.Lam[k][b & 1] : 0)));
  const fmse = (j, d) => { // cᵀ linMse(d) c for a 2J weight vector d on cᵀβⱼ: dᵀKd − 2 dᵀ(Eⱼ Λ c) + cᵀΛc
    const Kd = K.map((row) => sum(row.map((x, b) => x * d[b]))), lc = [0, 1].map((k) => sum(w.Lam[k].map((x, l) => x * c[l])));
    return sum(d.map((x, b) => x * Kd[b])) - 2 * (d[2 * j] * lc[0] + d[2 * j + 1] * lc[1]) + c[0] * lc[0] + c[1] * lc[1];
  };
  o.pred.forEach((p, j) => {
    for (let k = 0; k < 2; k++) for (let l = 0; l < 2; l++) close(sum(p.A[k].filter((_, b) => (b & 1) === l)), k === l ? 1 : 0, 1e-9, 'Aⱼ𝟙 = I');
    const d = p.A[0].map((x, b) => c[0] * x + c[1] * p.A[1][b]);
    close(fmse(j, d), p.mse, 1e-9, 'cᵀMc = linMse of the forecast weights (mse_forecast_blup)');
    for (let s = 0; s < 4; s++) { // any unbiased change: δ with 𝟙ᵀδ = 0 (forecast_mse_optimal)
      const dl = d.map(() => r.normal()); for (let l = 0; l < 2; l++) { const m = sum(dl.filter((_, b) => (b & 1) === l)) / J; dl.forEach((_, b) => { if ((b & 1) === l) dl[b] -= m; }); }
      assert.ok(fmse(j, d.map((x, b) => x + 0.01 * dl[b])) >= p.mse - 1e-12);
    }
  });
  let act = 0, pr = 0; const n = 4000;
  for (let k = 0; k < n; k++) {
    const dr = L.draw(w, r), od = L.oracle(w, dr.data);
    od.pred.forEach((p, j) => { act += (p.forecast - dr.target[j]) ** 2; pr += p.mse; });
  }
  close(act / pr, 1, 0.06, 'actual forecast error / cᵀMc with the true moments');
});

test('Damping and the PSD projection: θ̂ ∈ [0, 1], Λ̂ ⪰ 0; the common-trend fit has no slope spread', () => {
  const P = L.psd2([[1, 2], [2, 1]]);
  assert.ok(P[0][0] >= 0 && P[0][0] * P[1][1] - P[0][1] ** 2 > -1e-12);
  close(P[0][0] + P[1][1], 3, 1e-12, 'keeps the positive eigenvalue');
  const w = L.makeWorld({ rAB: 0.8, J: 40 }), r = E.rng(9);
  for (let k = 0; k < 20; k++) {
    const { data } = L.draw(w, r);
    for (const f of ['indep', 'joint']) {
      const ft = L.fit(data, f);
      assert.ok(ft.theta >= 0 && ft.theta <= 1);
      assert.ok(ft.Lam[0][0] >= 0 && ft.Lam[1][1] >= 0 && ft.Lam[0][0] * ft.Lam[1][1] - ft.Lam[0][1] ** 2 > -1e-15);
    }
    const cm = L.fit(data, 'common');
    const slopes = cm.pred.map((p) => p.line[1]);
    slopes.forEach((s) => close(s, slopes[0], 1e-9, 'one slope for all'));
  }
});

test('Many draws: the joint fit is near the floor with year shocks, where ignoring them costs; no worse than S66’s without', () => {
  const s0 = L.simulate(L.makeWorld({}), 150, 1), s5 = L.simulate(L.makeWorld({ rho: 0.5 }), 150, 1);
  assert.ok(s0.joint.excess < s0.own.excess && s0.joint.excess < s0.common.excess, 'credibility on the slopes pays');
  assert.ok(Math.abs(s0.joint.excess - s0.indep.excess) < 0.03, `no shocks: joint ≈ indep (${s0.joint.excess}, ${s0.indep.excess})`);
  assert.ok(s5.joint.excess + s5.joint.se2 < s5.indep.excess, `shocks: joint ${s5.joint.excess} beats indep ${s5.indep.excess}`);
  assert.ok(s0.barRatio > 0.7 && s0.barRatio < 1.1, `plug-in error bar / actual ${s0.barRatio}`);
});

test('Every Lean name the card links is a proved declaration', () => {
  const proved = new Set(execFileSync('python3', [path.join(__dirname, '..', 'scripts', 'progress.py'), '--proved'], { encoding: 'utf8' }).split(/\s+/).filter(Boolean));
  for (const k in L.LEAN) assert.ok(proved.has('Credibility.' + L.LEAN[k]), L.LEAN[k]);
});
