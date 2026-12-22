// S214: a log-link GLM tariff fitted on the same data as the credibility step on top of it.
// World: entities in tariff cells, rate m_c·U (m_c the cell relativity, E U = 1, var U = τ², gamma), T years,
// volumes w, Var(X | U) = φ (m_c U)^p / w (p = 1: scaled Poisson; p = 1.5: compound Poisson–gamma).
// The tariff is one factor with C levels (a parameter per cell), or two additive factors (A × B cells).
// The fits never see m, U, τ², φ (methods 'oracle', 'true κ' excepted: they isolate one channel).
// Every entity-total R = ȳ/m̂ has volume W̃ = W m̂^(2−p) (handbook res:ratioUnits); ẑ = W̃/(W̃ + σ̂²/τ̂²); price m̂(1 + ẑ(R − 1)).
//   known     true tariff, τ² and σ² estimated around the known mean 1 (the reference, = 100)
//   one       one pass: GLM with weights w, Bühlmann–Straub τ̂² on the ratios, blend toward 1
//   one-zc    as one, blend toward the ẑ-weighted mean ratio (the usual BS collective)
//   iter      Ohlsson–Johansson (2004) loop: GLM with offset log Û, re-estimate σ², τ² (their (6), (7)), repeat
//   iter08    Ohlsson (2008) loop (via Campo–Antonio): as iter, but the level and τ̂² come from Bühlmann–Straub on y/m̂
//   corr      one pass with τ̂² corrected for the fitted tariff: (Σ W̃(R−1)² − (K−q)σ̂²)/Σ W̃(1−h_k), h the GLM leverage
//   corr-iter as corr, then the GLM refitted with weights w(1 − ẑ_k) and repeated (κ̂ = σ̂²/τ̂² held from corr)
//   glm       the GLM alone
//   one*, iter*  one pass and weights-w(1−z) iteration with the TRUE κ = σ²/τ² (only the level weights differ)
// Error of an entity: ((price − m U)/m)², averaged over entities; SE over replications of the paired difference.
// Run (two processes, then join; a fixed seed per world, so the output does not depend on the split):
//   node studies/runs/glm-onepass.js 1000 1 > a; node studies/runs/glm-onepass.js 1000 1.5 > b; cat a b > studies/runs/glm-onepass.out.txt
'use strict';
const E = require('../../app/engine.js');
const sum = (a) => { let s = 0; for (const x of a) s += x; return s; };

function lgamma(x) { const g = 7, c = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059,
  12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
  x -= 1; let a = c[0]; const t = x + g + 0.5; for (let i = 1; i < 9; i++) a += c[i] / (x + i);
  return 0.5 * Math.log(2 * Math.PI) + (x + 0.5) * Math.log(t) - t + Math.log(a); }

// ---- design: cells and the GLM's columns
function design(sc) {
  const cells = sc.two ? sc.two[0] * sc.two[1] : sc.C;
  let X = null;
  if (sc.two) { const [A, B] = sc.two; X = [];
    for (let a = 0; a < A; a++) for (let b = 0; b < B; b++) { const r = Array(A + B - 1).fill(0); r[0] = 1; if (a > 0) r[a] = 1; if (b > 0) r[A - 1 + b] = 1; X.push(r); } }
  const g = E.rng(911), rel = X ? (() => { const beta = X[0].map((_, i) => (i ? 0.4 * g.normal() : 0)); return X.map((r) => Math.exp(sum(r.map((x, i) => x * beta[i])))); })()
    : Array.from({ length: cells }, () => Math.exp(0.5 * g.normal()));
  const cell = [];
  for (let c = 0; c < cells; c++) { const n = sc.mix ? sc.mix[c % sc.mix.length] : sc.n; for (let i = 0; i < n; i++) cell.push(c); }
  return { cells, X, rel, cell, q: X ? X[0].length : cells };
}

function world(sc, D, g) {
  const { p, tau2, T } = sc, k = 1 / tau2, EUp = Math.exp(lgamma(k + p) - lgamma(k) - p * Math.log(k));
  const W0 = 5, sigma2 = (W0 * (1 - sc.z) / sc.z) * tau2, phi = sigma2 / EUp; // ẑ = sc.z at volume 5 (median entity, T = 5) and m = 1
  const K = D.cell.length, U = [], y = [], w = [], W = [], yb = [], S = [];
  for (let j = 0; j < K; j++) {
    const base = Math.exp(sc.s * g.normal()) * (sc.dom && j === 0 ? sc.dom : 1), u = g.gamma(k) / k, mu = D.rel[D.cell[j]] * u;
    const wj = [], yj = [];
    for (let t = 0; t < T; t++) {
      const v = base * Math.exp(0.2 * g.normal());
      let x;
      if (p === 1) x = (phi / v) * g.poisson((mu * v) / phi);
      else { const N = g.poisson((v * mu ** (2 - p)) / (phi * (2 - p))), al = (2 - p) / (p - 1), scale = (phi * (p - 1) * mu ** (p - 1)) / v;
        x = N > 0 ? g.gamma(N * al) * scale : 0; }
      wj.push(v); yj.push(x);
    }
    U.push(u); w.push(wj); y.push(yj); W.push(sum(wj)); const bar = sum(yj.map((x, t) => x * wj[t])) / sum(wj); yb.push(bar);
    S.push(sum(yj.map((x, t) => wj[t] * (x - bar) ** 2)));
  }
  return { U, w, y, W, yb, S, sigma2, kappa: sigma2 / tau2 };
}

// ---- the GLM on entity totals. mode 'offset': offset log u (u = 1: the plain GLM); mode 'weights': prior weights W·(1 − z).
function glm(D, d, p, mode, v) {
  const K = D.cell.length;
  const resp = mode === 'offset' ? d.yb.map((x, j) => x / v[j]) : d.yb;
  const pw = mode === 'offset' ? d.W.map((x, j) => x * v[j] ** (2 - p)) : d.W.map((x, j) => x * (1 - v[j]));
  const mc = new Array(D.cells);
  if (!D.X) {
    const num = Array(D.cells).fill(0), den = Array(D.cells).fill(0);
    for (let j = 0; j < K; j++) { num[D.cell[j]] += pw[j] * resp[j]; den[D.cell[j]] += pw[j]; }
    for (let c = 0; c < D.cells; c++) mc[c] = Math.max(num[c] / den[c], 1e-6); // a cell with no claims: floor
  } else {
    const cw = Array(D.cells).fill(0), cy = Array(D.cells).fill(0);
    for (let j = 0; j < K; j++) { cw[D.cell[j]] += pw[j]; cy[D.cell[j]] += pw[j] * resp[j]; }
    let b = D.X[0].map(() => 0); b[0] = Math.log(sum(cy) / sum(cw));
    for (let it = 0; it < 60; it++) {
      const A = b.map(() => b.map(() => 0)), rhs = b.map(() => 0);
      D.X.forEach((r, c) => { const eta = Math.max(-14, sum(r.map((x, a) => x * b[a]))), mu = Math.exp(eta), /* floor: a level with no claims */ Om = cw[c] * mu ** (2 - p), zz = eta + (cy[c] / cw[c] - mu) / mu;
        for (let a = 0; a < r.length; a++) { if (!r[a]) continue; rhs[a] += Om * zz; for (let e = 0; e < r.length; e++) if (r[e]) A[a][e] += Om; } });
      const nb = E.solve(A, rhs), diff = Math.max(...nb.map((x, a) => Math.abs(x - b[a]))); b = nb; if (diff < 1e-10) break;
    }
    D.X.forEach((r, c) => { mc[c] = Math.max(Math.exp(sum(r.map((x, a) => x * b[a]))), 1e-6); });
  }
  return D.cell.map((c) => mc[c]);
}

// ---- moments on ratios to a tariff m (per entity)
function moments(D, d, p, m, T) {
  const K = m.length, Wt = d.W.map((x, j) => x * m[j] ** (2 - p)), R = d.yb.map((x, j) => x / m[j]);
  let ss = 0; // Σ_t w m^(2−p) (y/m − R)² = m^(−p) Σ_t w (y − ȳ)²
  for (let j = 0; j < K; j++) ss += d.S[j] * m[j] ** -p;
  return { Wt, R, s2: ss / (K * (T - 1)) };
}
const tauKnown = (M) => Math.max(0, (sum(M.R.map((r, j) => M.Wt[j] * (r - 1) ** 2)) - M.R.length * M.s2) / sum(M.Wt)); // (7)
function tauBS(M) {
  const V = sum(M.Wt), mean = sum(M.R.map((r, j) => M.Wt[j] * r)) / V;
  return Math.max(0, (sum(M.R.map((r, j) => M.Wt[j] * (r - mean) ** 2)) - (M.R.length - 1) * M.s2) / (V - sum(M.Wt.map((x) => x * x)) / V));
}
function leverage(D, M) {
  const K = M.R.length, cw = Array(D.cells).fill(0);
  for (let j = 0; j < K; j++) cw[D.cell[j]] += M.Wt[j];
  if (!D.X) return M.Wt.map((x, j) => x / cw[D.cell[j]]);
  const A = D.X[0].map(() => D.X[0].map(() => 0));
  D.X.forEach((r, c) => r.forEach((x, a) => r.forEach((z, e) => { A[a][e] += cw[c] * x * z; })));
  const cx = D.X.map((r) => sum(E.solve(A, r).map((v, a) => v * r[a])));
  return M.Wt.map((x, j) => x * cx[D.cell[j]]);
}
function tauCorr(D, M) {
  const h = leverage(D, M), den = sum(M.Wt.map((x, j) => x * (1 - h[j])));
  if (!(den > 1e-9)) return 0;
  return Math.max(0, (sum(M.R.map((r, j) => M.Wt[j] * (r - 1) ** 2)) - (M.R.length - D.q) * M.s2) / den);
}

const zOf = (Wt, kappa) => Wt.map((x) => (kappa === Infinity ? 0 : x / (x + kappa)));
const kap = (s2, t2) => (t2 > 0 ? s2 / t2 : Infinity);
function price(m, R, z, coll = 1) { return m.map((x, j) => x * (coll + z[j] * (R[j] - coll))); }

const MAXIT = 20000;
// level refitted with weights w(1 − ẑ), κ fixed
function iterWeights(D, d, p, m0, kappa) {
  let m = m0, it = 0, ok = false;
  for (; it < MAXIT; it++) {
    const z = zOf(d.W.map((x, j) => x * m[j] ** (2 - p)), kappa);
    const nm = glm(D, d, p, 'weights', z);
    const diff = Math.max(...nm.map((x, j) => Math.abs(x / m[j] - 1))); m = nm; if (diff < 1e-8) { ok = true; break; }
  }
  return { m, ok, it };
}
// Ohlsson–Johansson loop
function iterOJ(D, d, p, T, m0) {
  let m = m0, prev = null, ok = false, it = 0, M, t2, z, u;
  for (; it < MAXIT; it++) {
    M = moments(D, d, p, m, T); t2 = tauKnown(M); z = zOf(M.Wt, kap(M.s2, t2)); u = z.map((x, j) => 1 + x * (M.R[j] - 1));
    if (prev && Math.max(...u.map((x, j) => Math.abs(x * m[j] / prev[j] - 1))) < 1e-8) { ok = true; break; }
    prev = u.map((x, j) => x * m[j]);
    m = glm(D, d, p, 'offset', u.map((x) => Math.max(x, 1e-6)));
  }
  return { m, M, t2, z, ok, it };
}

// Ohlsson (2008) as restated by Campo & Antonio (2022, Algorithm 1): the offset GLM gives the relativities only;
// the overall level c is the credibility collective of y/m̂ (ẑ-weighted), and Û = 1 + ẑ(R/c − 1).
function iter08(D, d, p, T, m0) {
  let m = m0, prev = null, ok = false, it = 0, price1;
  for (; it < MAXIT; it++) {
    const M = moments(D, d, p, m, T), vol = sum(M.R.map((r, j) => M.Wt[j] * r)) / sum(M.Wt); // τ̂² of R is var U·vol²
    const z = zOf(M.Wt, kap(M.s2, tauBS(M))), zs = sum(z), c = zs > 0 ? sum(z.map((x, j) => x * M.R[j])) / zs : vol;
    const u = z.map((x, j) => 1 + x * (M.R[j] / c - 1)); price1 = m.map((x, j) => x * c * u[j]);
    if (prev && Math.max(...price1.map((x, j) => Math.abs(x - prev[j]) / m[j])) < 1e-8) { ok = true; break; }
    prev = price1; m = glm(D, d, p, 'offset', u.map((x) => Math.max(x, 1e-6)));
  }
  return { price: price1, ok, it };
}

const METHODS = ['oracle', 'known', 'one', 'one-zc', 'iter', 'iter08', 'corr', 'corr-iter', 'glm', 'one*', 'iter*'];
function run(sc, reps, seed = 1) {
  const D = design(sc), g = E.rng(seed), { p, T } = sc, K = D.cell.length, ones = Array(K).fill(1);
  const acc = {}, keys = ['known', 'one', 'iter', 'corr'];
  for (const n of METHODS) acc[n] = { mse: [], vw: 0, dom: 0, bal: 0 };
  const st = {}; for (const n of keys) st[n] = { t2: 0, z0: 0, dz: 0 };
  let fail08 = 0, failOJ = 0, failW = 0, itOJ = 0, slow = 0;
  for (let r = 0; r < reps; r++) {
    const d = world(sc, D, g), mTrue = D.cell.map((c) => D.rel[c]);
    const zTrue = zOf(d.W.map((x, j) => x * mTrue[j] ** (2 - p)), d.kappa);
    const P = {};
    { const Wt = d.W.map((x, j) => x * mTrue[j] ** (2 - p)); P.oracle = price(mTrue, d.yb.map((x, j) => x / mTrue[j]), zOf(Wt, d.kappa)); }
    const Mk = moments(D, d, p, mTrue, T), tk = tauKnown(Mk), zk = zOf(Mk.Wt, kap(Mk.s2, tk)); P.known = price(mTrue, Mk.R, zk);
    const m1 = glm(D, d, p, 'offset', ones), M1 = moments(D, d, p, m1, T), t1 = tauBS(M1), z1 = zOf(M1.Wt, kap(M1.s2, t1));
    P.one = price(m1, M1.R, z1);
    const zs = sum(z1); P['one-zc'] = price(m1, M1.R, z1, zs > 0 ? sum(z1.map((z, j) => z * M1.R[j])) / zs : 1);
    const I = iterOJ(D, d, p, T, m1); P.iter = price(I.m, I.M.R, I.z); if (!I.ok) failOJ++; itOJ += I.it; if (I.it >= 500) slow++;
    const H = iter08(D, d, p, T, m1); P.iter08 = H.price; if (!H.ok) fail08++;
    const tc = tauCorr(D, M1), zc = zOf(M1.Wt, kap(M1.s2, tc)); P.corr = price(m1, M1.R, zc);
    const J = iterWeights(D, d, p, m1, kap(M1.s2, tc)), MJ = moments(D, d, p, J.m, T); if (!J.ok) failW++;
    P['corr-iter'] = price(J.m, MJ.R, zOf(MJ.Wt, kap(M1.s2, tc)));
    P.glm = m1;
    P['one*'] = price(m1, M1.R, zOf(M1.Wt, d.kappa));
    const J2 = iterWeights(D, d, p, m1, d.kappa), M2 = moments(D, d, p, J2.m, T); P['iter*'] = price(J2.m, M2.R, zOf(M2.Wt, d.kappa));
    const truth = mTrue.map((x, j) => x * d.U[j]), V = sum(d.W), totT = sum(truth.map((x, j) => x * d.W[j]));
    for (const n of METHODS) {
      const e = P[n].map((x, j) => ((x - truth[j]) / mTrue[j]) ** 2), a = acc[n];
      a.mse.push(sum(e) / K); a.vw += sum(e.map((x, j) => x * d.W[j])) / V; a.dom += e[0]; a.bal += sum(P[n].map((x, j) => x * d.W[j])) / totT;
    }
    const S = { known: [tk, zk], one: [t1, z1], iter: [I.t2, I.z], corr: [tc, zc] };
    for (const n of keys) { const [t, z] = S[n]; st[n].t2 += t / sc.tau2; st[n].z0 += t === 0 ? 1 : 0; st[n].dz += sum(z.map((x, j) => x - zTrue[j])) / K; }
  }
  return { sc, reps, acc, st, fail08, slow, failOJ, failW, itOJ: itOJ / reps, D };
}

// ---- report
const mean = (a) => sum(a) / a.length;
const se = (a) => { const m = mean(a); return Math.sqrt(sum(a.map((x) => (x - m) ** 2)) / (a.length * (a.length - 1))); };
function report(label, res) {
  const { acc, st, reps } = res, ref = mean(acc.known.mse);
  const rel = (n) => (100 * mean(acc[n].mse)) / ref;
  const dif = (a, b) => { const d = acc[a].mse.map((x, i) => x - acc[b].mse[i]); return `${((100 * mean(d)) / ref).toFixed(1)}±${((100 * se(d)) / ref).toFixed(1)}`; };
  console.log(`\n${label}   (known-tariff MSE ${ref.toFixed(4)})`);
  console.log('  MSE, known = 100: ' + METHODS.map((n) => `${n} ${rel(n).toFixed(1)}`).join('  '));
  console.log(`  paired (points): one−iter ${dif('one', 'iter')}  one−corr ${dif('one', 'corr')}  corr−corr-iter ${dif('corr', 'corr-iter')}  iter−corr-iter ${dif('iter', 'corr-iter')}  one−iter08 ${dif('one', 'iter08')}  iter08−corr-iter ${dif('iter08', 'corr-iter')}  weights channel (one*−iter*) ${dif('one*', 'iter*')}`);
  console.log('  τ̂²/τ² (share zero), mean ẑ − z: ' + ['known', 'one', 'iter', 'corr'].map((n) => `${n} ${(st[n].t2 / reps).toFixed(2)} (${((100 * st[n].z0) / reps).toFixed(0)}%), ${(st[n].dz / reps).toFixed(3)}`).join(' | '));
  console.log('  balance Σw·price/Σw·true: ' + ['known', 'one', 'one-zc', 'iter', 'iter08', 'corr', 'corr-iter', 'glm'].map((n) => `${n} ${(acc[n].bal / reps).toFixed(3)}`).join('  '));
  if (res.sc.dom) console.log('  dominant entity, MSE known = 100: ' + METHODS.map((n) => `${n} ${((100 * acc[n].dom) / acc.known.dom).toFixed(0)}`).join('  '));
  console.log('  volume-weighted MSE, known = 100: ' + ['one', 'iter', 'iter08', 'corr', 'corr-iter', 'glm'].map((n) => `${n} ${((100 * acc[n].vw) / acc.known.vw).toFixed(0)}`).join('  '));
  const big = ['one', 'iter', 'iter08', 'corr', 'corr-iter'].map((n) => [n, acc[n].mse.filter((x) => x > 10 * ref).length]).filter((x) => x[1] > 0);
  if (big.length) console.log(`  replications with MSE above 10 × the known-tariff mean: ${big.map((x) => x.join(' ')).join(', ')} of ${reps}`);
  console.log(`  iter: rounds mean ${res.itOJ.toFixed(0)}, needing over 500 ${res.slow}/${reps}; no convergence in ${MAXIT}: iter ${res.failOJ}, iter08 ${res.fail08}, corr-iter ${res.failW}`);
}

module.exports = { run, report, design, world, glm, iterWeights };
if (require.main === module) {
  const base = { C: 20, n: 5, T: 5, z: 0.5, s: 1, tau2: 0.25 };
  const R = +process.argv[2] || 2000;
  const only = +process.argv[3] || 0;
  if (only !== 1.5) console.log(`S214. ${R} replications per world; base: ${JSON.stringify(base)} (20 cells, a parameter each); z = credibility of a median entity with T = 5.`);
  const go = (label, o, reps = R) => report(label, run({ ...base, ...o }, reps));
  for (const p of only ? [only] : [1, 1.5]) {
    console.log(`\n=================== p = ${p} ===================`);
    console.log('\n--- entities per cell × z');
    for (const z of [0.2, 0.5, 0.8]) {
      for (const n of [2, 5, 10, 30]) go(`n=${n} z=${z}`, { p, n, z }, n === 30 ? R / 2 : R);
      go(`n=1 and 2 alternating, z=${z}`, { p, z, mix: [1, 2] });
    }
    console.log('\n--- years');
    for (const T of [2, 10]) for (const n of [2, 5, 30]) go(`T=${T} n=${n}`, { p, T, n }, n === 30 ? R / 2 : R);
    console.log('\n--- volume spread (lognormal log-sd s)');
    for (const s of [0, 2]) for (const n of [2, 5, 30]) go(`s=${s} n=${n}`, { p, s, n }, n === 30 ? R / 2 : R);
    console.log('\n--- one dominant entity in cell 1 (volume ×50)');
    for (const n of [2, 5, 30]) go(`dominant n=${n}`, { p, n, dom: 50 }, n === 30 ? R / 2 : R);
    console.log('\n--- small τ² (0.05), z = 0.2');
    for (const n of [2, 5, 30]) go(`tau2=0.05 n=${n}`, { p, n, tau2: 0.05, z: 0.2 }, n === 30 ? R / 2 : R);
    console.log('\n--- two additive factors, 5 × 4 cells, 8 parameters');
    for (const n of [1, 2, 5]) go(`5x4 n=${n}`, { p, two: [5, 4], n });
  }
}
