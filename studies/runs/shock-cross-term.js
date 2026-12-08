// S146 (Deep Review lead 4, hypothesis H4 of S13): the plug-in cross term E[AB] against the damping θ
// in J equicorrelated cohorts of equal volume with a common year shock.
// A = oracle rate − μⱼ, B = fit rate − oracle rate (Core.Target.integral_sq_plugIn; E.simulate's `split`),
// exposure-weighted (here: equal weights), E[AB] per cohort.
// Part 1: own exchangeable generator (laws of shock, idiosyncratic noise and levels set apart), pooled fit
//   ẑ(θ) = τ̂²/(τ̂² + v̂' + (1 − θ)ĉ), rate = m̄ + ẑ(mⱼ − m̄), against the first-order formula
//   E[AB] ≈ −(J−1)τ⁴v'[κₑv' + κᵤ(v' + h)] / (J²(τ² + v')(τ² + v' + h)²),  h = (1 − θ)ρv.
// Part 2: the engine's fitCorr({ common: true, theta }) on E.draw with equal volumes (default gamma laws).
// Run: node studies/runs/shock-cross-term.js [draws]
'use strict';
const E = require('../../app/engine.js');
const N = +(process.argv[2] || 200000);

const LAW = {
  normal: { d: (r) => r.normal(), k: 0 },
  'gamma4': { d: (r) => r.skewed(4), k: 1.5 },
  'gamma2': { d: (r) => r.skewed(2), k: 3 },
  'gamma0.5': { d: (r) => r.skewed(0.5), k: 12 },
};
const THETAS = [0, 0.5, 0.9, 1];

function formula(J, T, tau2, v, rho, ke, ku, theta) {
  const vp = (1 - rho) * v, s = tau2 + vp, h = (1 - theta) * rho * v, g = s + h;
  return -(J - 1) * tau2 * tau2 * vp * (ke * vp + ku * (vp + h)) / (J * J * s * g * g);
}

// One world: per-year noise of cohort j: sqrt(T v)(√ρ ηₜ + √(1−ρ) ξⱼₜ), so Var(mean) = v, corr ρ.
const run = (...a) => runN(N, ...a);
function runN(N, J, T, rho, tau, v, shock, xi, lev, seed, clip) {
  const r = E.rng(seed), a = Math.sqrt(rho), b = Math.sqrt(1 - rho), sy = Math.sqrt(T * v), tau2 = tau * tau;
  const z = tau2 / (tau2 + (1 - rho) * v);
  const acc = THETAS.map(() => ({ c: 0, cc: 0, b2: 0 }));
  const X = Array.from({ length: J }, () => new Array(T).fill(0)), mu = new Array(J), m = new Array(J), eta = new Array(T);
  for (let k = 0; k < N; k++) {
    for (let t = 0; t < T; t++) eta[t] = shock.d(r);
    for (let j = 0; j < J; j++) {
      mu[j] = 1 + tau * lev.d(r);
      let s = 0;
      for (let t = 0; t < T; t++) { X[j][t] = mu[j] + sy * (a * eta[t] + b * xi.d(r)); s += X[j][t]; }
      m[j] = s / T;
    }
    // pooled Σ̂ of the means: diagonal and off-diagonal averages of Ŝᵢⱼ/T, Ŝ the per-year sample covariance
    let dg = 0, od = 0;
    for (let i = 0; i < J; i++) for (let j = i; j < J; j++) {
      let q = 0;
      for (let t = 0; t < T; t++) q += (X[i][t] - m[i]) * (X[j][t] - m[j]);
      q /= (T - 1) * T;
      if (i === j) dg += q; else od += q;
    }
    dg /= J; od /= J * (J - 1) / 2;
    const vd = dg - od, mb = m.reduce((x, y) => x + y, 0) / J, mub = mu.reduce((x, y) => x + y, 0) / J;
    let D = 0;
    for (let j = 0; j < J; j++) D += (m[j] - mb) ** 2;
    let t2 = D / (J - 1) - vd;
    if (clip) t2 = Math.max(t2, 0);
    THETAS.forEach((th, i) => {
      const zh = t2 / (t2 + vd + (1 - th) * od);
      let ab = 0, bb = 0;
      for (let j = 0; j < J; j++) {
        const A = mb + z * (m[j] - mb) - mu[j], B = (zh - z) * (m[j] - mb);
        ab += A * B; bb += B * B;
      }
      ab /= J; bb /= J;
      acc[i].c += ab; acc[i].cc += ab * ab; acc[i].b2 += bb;
    });
  }
  return acc.map((x) => { const c = x.c / N; return { c, se: Math.sqrt(Math.max(x.cc / N - c * c, 0) / N), b2: x.b2 / N }; });
}

const T = 10, tau = 0.1, v = 36 / (500 * T);   // engine defaults: τ = 0.1, σ = 6, 500 vehicle-years a year
const f6 = (x) => (x * 1e6).toFixed(2).padStart(8);
console.log(`draws ${N}; T = ${T}, τ = ${tau}, v = σ²/(wT) = ${v.toFixed(4)}; E[AB] and E B² in units of 1e-6 (per cohort)`);
console.log('Part 1: own exchangeable generator, pooled fit, τ̂² not clipped (the formula\'s setting)');
console.log('J  ρ    shock     noise     levels  |  θ:  E[AB] ± se  (formula)  E B²');
const cases = [
  [10, 0.5, 'normal', 'normal', 'normal'],
  [10, 0.5, 'gamma0.5', 'normal', 'normal'],
  [10, 0.5, 'normal', 'gamma0.5', 'normal'],
  [10, 0.5, 'normal', 'normal', 'gamma0.5'],
  [10, 0.5, 'gamma2', 'gamma2', 'gamma4'],
  [10, 0.5, 'normal', 'gamma2', 'gamma4'],
  [10, 0.9, 'gamma2', 'gamma2', 'gamma4'],
  [10, 0.9, 'gamma0.5', 'gamma0.5', 'gamma0.5'],
  [10, 0.9, 'normal', 'gamma0.5', 'gamma0.5'],
  [20, 0.5, 'gamma2', 'gamma0.5', 'gamma0.5'],
  [5, 0.5, 'gamma2', 'gamma0.5', 'gamma0.5'],
];
for (const [J, rho, sh, xi, lv] of cases) {
  const res = run(J, T, rho, tau, v, LAW[sh], LAW[xi], LAW[lv], 2026, false);
  const ke = LAW[xi].k / T, ku = LAW[lv].k;
  console.log(`${String(J).padEnd(2)} ${rho.toFixed(1)}  ${sh.padEnd(9)} ${xi.padEnd(9)} ${lv.padEnd(8)}|`);
  res.forEach((x, i) => console.log(`        θ = ${THETAS[i].toFixed(1)}: ${f6(x.c)} ± ${f6(x.se).trim()}  (${f6(formula(J, T, tau * tau, v, rho, ke, ku, THETAS[i])).trim()})  ${f6(x.b2)}`));
}

console.log('\nPart 1c: the formula as J grows (levels gamma4 only, shock and noise normal; ρ = 0.5), θ = 0 and 1, J·E[AB] (1e-6)');
for (const J of [5, 10, 20, 50, 100]) {
  const NJ = Math.round(N * 10 / J);
  const res = runN(NJ, J, T, 0.5, tau, v, LAW.normal, LAW.normal, LAW.gamma4, 2026, false);
  console.log(`J = ${String(J).padEnd(3)} θ = 0: ${f6(J * res[0].c)} ± ${f6(J * res[0].se).trim()} (${f6(J * formula(J, T, tau * tau, v, 0.5, 0, 1.5, 0)).trim()})   θ = 1: ${f6(J * res[3].c)} ± ${f6(J * res[3].se).trim()} (${f6(J * formula(J, T, tau * tau, v, 0.5, 0, 1.5, 1)).trim()})`);
}

console.log('\nPart 1b: the same with τ̂² clipped at 0 (as the engine), J = 10, ρ = 0.9, gamma2/gamma2/gamma4');
run(10, T, 0.9, tau, v, LAW.gamma2, LAW.gamma2, LAW.gamma4, 2026, true)
  .forEach((x, i) => console.log(`        θ = ${THETAS[i].toFixed(1)}: ${f6(x.c)} ± ${f6(x.se).trim()}  E B² ${f6(x.b2)}`));

// Part 2: the engine's own fit and draws (equal volumes, default gamma laws), cross term as in E.simulate's split.
console.log('\nPart 2: engine, E.draw (spread 0, growth 0) and E.fitCorr({ common: true, theta }), split as E.simulate');
const N2 = Math.round(N / 10);
for (const [J, rho] of [[10, 0.5], [10, 0.9]]) {
  const world = E.makeWorld({ J, T, rho, spread: 0, growth: 0 }), r = E.rng(7);
  const vv = 36 / (500 * T), z = tau * tau / (tau * tau + (1 - rho) * vv);
  const acc = THETAS.map(() => ({ c: 0, cc: 0, b2: 0, fail: 0 }));
  for (let k = 0; k < N2; k++) {
    const { levels, data } = E.draw(world, r), m = data.X.map((row) => row.reduce((x, y) => x + y, 0) / T);
    const mb = m.reduce((x, y) => x + y, 0) / J;
    THETAS.forEach((th, i) => {
      let f;
      try { f = E.fitCorr(data, { common: true, theta: th }); } catch (e) { acc[i].fail++; return; }
      let ab = 0, bb = 0;
      for (let j = 0; j < J; j++) {
        const br = mb + z * (m[j] - mb), A = br - levels[j], B = f.rates[j] - br;
        ab += A * B; bb += B * B;
      }
      ab /= J; bb /= J; acc[i].c += ab; acc[i].cc += ab * ab; acc[i].b2 += bb;
    });
  }
  console.log(`J = ${J}, ρ = ${rho}, noise gamma2, levels gamma4`);
  acc.forEach((x, i) => {
    const n = N2 - x.fail, c = x.c / n, se = Math.sqrt(Math.max(x.cc / n - c * c, 0) / n);
    console.log(`        θ = ${THETAS[i].toFixed(1)}: ${f6(c)} ± ${f6(se).trim()}  (formula ${f6(formula(J, T, tau * tau, vv, rho, 0.3, 1.5, THETAS[i])).trim()})  E B² ${f6(x.b2 / n)}${x.fail ? `  (${x.fail} not PD)` : ''}`);
  });
}
