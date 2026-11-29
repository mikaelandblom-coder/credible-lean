// How much does corrBS's variance blend trust σ̂ⱼ² when a cohort has few years? (owner, 2026-11-29: "with only 2
// observations the confidence in the cohort sigma should be about 0".) The blend is ζⱼ = β²/(β² + Wⱼ) with Wⱼ, the
// noise of σ̂ⱼ², estimated from the cohort's own yearly terms uⱼₜ = wⱼₜ(Xⱼₜ − μ̂ⱼ)²·T/(T − 1).
// (1) Exact: with T = 2 and equal volumes the two terms are equal (Xⱼ₁ − μ̂ⱼ = −(Xⱼ₂ − μ̂ⱼ)), so Wⱼ = 0 and ζⱼ = 1
//     whatever the data: full trust in a variance from two years. With unequal volumes Wⱼ is small, not 0.
// (2) In a simulated world, the distribution of ζⱼ by T for own-data Wⱼ, the corrected Wⱼ (Finding 47, opts.corrW),
//     and a model Wⱼ = σ̃⁴·2/(T − 1) (normal-theory relative noise, the same for every cohort).
// (3) Workers' compensation (S86), held out, with the same three choices plus a blend on the log scale.
// Run: node studies/runs/vc-few-years.js
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const q = (a, p) => { const s = [...a].sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const qs = (a, d = 2) => [0.1, 0.5, 0.9].map((p) => q(a, p).toFixed(d)).join(' / ');

// (1) T = 2, equal and unequal volumes.
{
  const r = E.rng(3), J = 8;
  for (const [label, wf] of [['equal volumes', () => [100, 100]], ['volumes ×2 apart', () => [100, 200]]]) {
    const w = Array.from({ length: J }, wf), X = w.map(() => [1 + 0.1 * r.normal(), 1 + 0.1 * r.normal()]);
    const p = E.vcEstimate({ X, w });
    console.log(`T = 2, ${label}: Wⱼ ${p.W.map((x) => x.toExponential(1)).join(' ')}; ζⱼ ${p.zeta.map((x) => x.toFixed(2)).join(' ')}`);
  }
}

// corrBS on given σ̃ⱼ² (ρ̂ pooled moment equation, τ̂² thesis estimator on Σ̂), as in workerscomp-varW.js.
function blendOn(data, s2) {
  const { m, wt } = E.cohortMeans(data), J = m.length, T = data.X[0].length, sd = s2.map(Math.sqrt);
  let qn = 0, qa = 0; const S = [];
  for (let i = 0; i < J; i++) { S.push([]); for (let j = 0; j < J; j++) {
    let s = 0, qq = 0;
    for (let t = 0; t < T; t++) { const c = Math.sqrt(data.w[i][t] * data.w[j][t]); s += c; qq += c * (data.X[i][t] - m[i]) * (data.X[j][t] - m[j]); }
    S[i].push(s); if (j > i) { qn += qq; qa += sd[i] * sd[j] * ((T - 2) + s * s / (wt[i] * wt[j])); }
  } }
  const rho = Math.min(Math.max(qn / qa, 0), 1 - 1e-9);
  const Sig = S.map((row, i) => row.map((x, j) => (i === j ? s2[i] / wt[i] : rho * sd[i] * sd[j] * x / (wt[i] * wt[j]))));
  const t2 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((row, i) => row.map((x, j) => (i === j ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(K, t2);
  return E.blend(m, t2 > 0 ? z : z.map(() => 0), b).rates;
}
// The three blends of σ̂ⱼ² with the pooled σ̂² (linear scale) and one on the log scale.
function s2Of(data, mode) {
  const T = data.X[0].length, c = 2 / (T - 1);
  if (mode === 'own') return E.vcEstimate(data).s2;
  if (mode === 'corrW') return E.vcEstimate(data, { corrW: true }).s2;
  const p = E.vcEstimate(data), J = p.own.length;
  if (mode === 'model') {   // Wⱼ = σ̂⁴·2/(T − 1): every cohort's σ̂ⱼ² is as noisy, relatively, as T allows
    const Wm = p.own.map(() => p.pooled ** 2 * c);
    const b2 = Math.max(0, sum(p.own.map((x) => (x - p.pooled) ** 2)) / (J - 1) - Wm[0]);
    const z = b2 > 0 ? b2 / (b2 + Wm[0]) : 0;
    return p.own.map((x) => z * x + (1 - z) * p.pooled);
  }
  // 'log': blend log σ̂ⱼ² with their mean; noise of log σ̂ⱼ² ≈ 2/(T − 1) (normal theory), spread of log σⱼ² by
  // moments; a cohort with σ̂ⱼ² = 0 has no log and gets the group value.
  const ok = p.own.map((x, j) => j).filter((j) => p.own[j] > 0), L = ok.map((j) => Math.log(p.own[j]));
  const mL = sum(L) / L.length, b2 = Math.max(0, sum(L.map((x) => (x - mL) ** 2)) / (L.length - 1) - c), z = b2 > 0 ? b2 / (b2 + c) : 0;
  return p.own.map((x) => Math.exp(x > 0 ? z * Math.log(x) + (1 - z) * mL : mL));
}
const MODES = ['own', 'corrW', 'model', 'log'];

// (2) Simulated: the app's default world, σⱼ spread, T = 2..10; ζ by mode and the MSE of the rates.
{
  console.log('\nsimulated (app world, J = 8, noiseSpread 2, ρ = 0.3, 400 draws): rates MSE relative to the floor | ζⱼ 10/50/90%');
  for (const T of [2, 3, 5, 10]) {
    const world = E.makeWorld({ J: 8, T, rho: 0.3, noiseSpread: 2 }), r = E.rng(11), acc = MODES.map(() => 0), zs = { own: [], corrW: [] };
    const fl = E.bestBlendWeights(E.trueK(world), world.truth.tau2);
    let a0 = 0;
    for (let n = 0; n < 400; n++) {
      const dr = E.draw(world, r), d = dr.data, m = E.cohortMeans(d).m, se = (x) => E.weightedSE(d, x, dr.levels);
      a0 += se(E.blend(m, fl.z, fl.b).rates);
      MODES.forEach((md, i) => { acc[i] += se(blendOn(d, s2Of(d, md))); });
      for (const md of ['own', 'corrW']) zs[md].push(...E.vcEstimate(d, { corrW: md === 'corrW' }).zeta);
    }
    console.log(`  T = ${String(T).padStart(2)}  ` + MODES.map((md, i) => `${md} ${(100 * acc[i] / a0).toFixed(0)}`).join('  ') +
      `   | ζ own ${qs(zs.own)}, corrW ${qs(zs.corrW)}`);
  }
}

// (3) Workers' compensation, held out (S86's protocol).
{
  const rows = fs.readFileSync(path.join(__dirname, '../data/workerscomp.csv'), 'utf8').split('\n')
    .filter((l) => l && !l.startsWith('#') && !l.startsWith('CL')).map((l) => l.split(',').map(Number));
  const cls = [...new Set(rows.map((r) => r[0]))].sort((a, b) => a - b), T = 7;
  const X = cls.map(() => Array(T).fill(0)), W = cls.map(() => Array(T).fill(0));
  for (const [c, y, pr, loss] of rows) { const j = cls.indexOf(c); W[j][y - 1] = pr / 1e6; X[j][y - 1] = pr > 0 ? 100 * loss / pr : 0; }
  const cut = (a, t0, t1) => a.map((r) => r.slice(t0, t1)), names = ['pool', 'BS', ...MODES], tot = names.map(() => [0, 0]);
  for (const k of [2, 3, 4, 5, 6]) {
    const fit = { X: cut(X, 0, k), w: cut(W, 0, k) }, wtk = E.cohortMeans(fit).wt, med = q(wtk, 0.5), y = X.map((r) => r[k]);
    const R = [E.fitPool(fit).rates, E.fitBS(fit).rates, ...MODES.map((md) => blendOn(fit, s2Of(fit, md)))];
    R.forEach((rr, i) => [false, true].forEach((small, s) => {
      const w = W.map((r, j) => (!small || wtk[j] < med ? r[k] : 0));
      tot[i][s] += sum(rr.map((x, j) => w[j] * (x - y[j]) ** 2)) / sum(w);
    }));
    if (k === 2) console.log(`\nworkers' comp, fit on 2 years: ζⱼ own-W ${qs(E.vcEstimate(fit).zeta)} (Wⱼ = 0 for ${E.vcEstimate(fit).W.filter((x) => x === 0).length} of ${cls.length})`);
  }
  console.log('workers\' comp held out (fit years 1..k, predict k + 1, k = 2..6, summed), relative to pool: all | small classes');
  names.forEach((n, i) => console.log(`  ${n.padEnd(6)} ${(100 * tot[i][0] / tot[0][0]).toFixed(1).padStart(6)} | ${(100 * tot[i][1] / tot[0][1]).toFixed(1).padStart(6)}`));
}
