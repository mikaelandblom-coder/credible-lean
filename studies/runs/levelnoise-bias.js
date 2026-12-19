// S175: does the fitted portfolio level stay unbiased when the noise variance grows with the level?
// (Review B2, paper/reviews/2026-12-07-deep-review.md; Core.Estimates.integral_crossFit_sub_eq_zero needs
// cov(d^, level) = 0; Finding 116, S173/S174, Finding 69.)
// World: mu_j skewed (lognormal CV 0.8 or gamma shape 1.5, mean 1, tau^2 = Var mu_j), volumes v_j lognormal CV 1
// (independent of the level, w_jt = v_j), X_jt = mu_j + sqrt(phi mu_j^p / w_jt) * eps, eps standardized gamma(4)
// (skew 1), p in {0, 1, 1.5, 2}; phi set so that E sigma_j^2 / (T v_j) averages tau^2 (Z about 0.5).
// Noise independent across cohorts (rho = 0): the fit still estimates rho^ (S106), as the app does.
// Fits (all from app/engine.js, the fit never sees mu_j, sigma_j, tau^2 except the labelled oracles):
//   vc      E.fitVC default (credibility-weighted per-cohort variances, MINQUE tau^2)
//   vcP     E.fitVC {pooled:true} (one sigma^2)
//   lvl     vcP on ratio units X/m_j with volumes w m_j^(2-p^) (S174), m_j = c s_j^a from a noisy level index s_j = mu_j e^(0.3 z)
//   bs      E.fitBS (thesis eq. (13), uncorrelated)
//   vcT/vcPT  vc / vcP with tau^2 set to the true Var mu (isolates the tau^2^ channel)
//   orS     oracle GLS with the TRUE per-cohort sigma_j^2 and tau^2 (sees the level through the weights)
//   orP     oracle GLS with the TRUE pooled E sigma_j^2 / w_j* and tau^2 (weights do not see the level; Finding 69)
//   xf/xfP  two-fold cross-fit over years (vc / vcP): weights b from one half of the years, means from the other half
// Targets: level = mu^ = sum b_j m_j against E mu = 1 (for lvl: (1/J) sum m_j mu^Y); premium = sum V_j rate_j against
// sum V_j mu_j (V_j = w_j*), per-cohort MSE against mu_j in units of tau^2.
// Run: node studies/runs/levelnoise-bias.js [reps=2000] [T=6]
'use strict';
const E = require('../../app/engine.js');
const R = +(process.argv[2] || 2000), T = +(process.argv[3] || 6);
const sum = (a) => a.reduce((s, x) => s + x, 0), mean = (a) => sum(a) / a.length;
// ---- prior level fit (S174's levelFit / powerP, on cohort means)
function levelFit(Lb, s) {
  const x = s.map(Math.log); let a = 1, lc = Math.log(Math.max(mean(Lb), 1e-3)) - mean(x);
  for (let it = 0; it < 100; it++) {
    const mu = x.map((xi) => Math.exp(lc + a * xi)), r = Lb.map((l, j) => l - mu[j]);
    const g0 = sum(r), g1 = sum(r.map((v, j) => v * x[j]));
    const h00 = sum(mu), h01 = sum(mu.map((v, j) => v * x[j])), h11 = sum(mu.map((v, j) => v * x[j] * x[j]));
    const det = h00 * h11 - h01 * h01, da = (h00 * g1 - h01 * g0) / det, dc = (h11 * g0 - h01 * g1) / det;
    if (!isFinite(da) || !isFinite(dc)) break;
    const cl = (v) => Math.max(-1, Math.min(1, v)); // damped Newton, exponent kept in [0, 4]: S174's undamped step can diverge on a noisy index
    lc += cl(dc); a = Math.min(4, Math.max(0, a + cl(da))); if (Math.abs(da) + Math.abs(dc) < 1e-12) break;
  }
  return { a, m: x.map((xi) => Math.exp(lc + a * xi)) };
}
function powerP(s2, m) {
  const ix = s2.map((v, j) => j).filter((j) => s2[j] > 0), x = ix.map((j) => Math.log(m[j])), y = ix.map((j) => Math.log(s2[j]));
  const xb = mean(x), yb = mean(y), p = sum(x.map((v, i) => (v - xb) * (y[i] - yb))) / sum(x.map((v) => (v - xb) ** 2));
  return Math.min(2, Math.max(1, isFinite(p) ? p : 1));
}
const ones = (J, T, f) => Array.from({ length: J }, (_, j) => new Array(T).fill(f(j)));
function wmeans(X, W, ts) { return X.map((r, j) => sum(ts.map((t) => W[j][t] * r[t])) / sum(ts.map((t) => W[j][t]))); }
function glsFromVar(m, v, tau2) { // oracle/any: z, b from per-cohort noise variance of the mean v_j and tau2
  const u = v.map((x) => 1 / (tau2 + x)), su = sum(u), b = u.map((x) => x / su), mu = sum(b.map((x, j) => x * m[j]));
  const z = v.map((x) => tau2 / (tau2 + x));
  return { b, z, mu, rates: m.map((x, j) => z[j] * x + (1 - z[j]) * mu) };
}
const ARMS = ['vc', 'vcP', 'lvl', 'bs', 'vcT', 'vcPT', 'orS', 'orP', 'xf', 'xfP'];
function cell(fam, J, p, seed) {
  const u = E.rng(seed), sLn = Math.sqrt(Math.log(1 + 0.64)), sV = Math.sqrt(Math.log(2));
  const drawMu = () => fam === 'ln' ? Math.exp(sLn * u.normal() - sLn * sLn / 2) : u.gamma(1.5) / 1.5;
  const tau2 = fam === 'ln' ? 0.64 : 1 / 1.5;
  // E mu^p by a big draw (fixed per cell, deterministic)
  let emp = 0; { const u2 = E.rng(999); const old = drawMu; for (let i = 0; i < 20000; i++) { const x = fam === 'ln' ? Math.exp(sLn * u2.normal() - sLn * sLn / 2) : u2.gamma(1.5) / 1.5; emp += x ** p; } emp /= 20000; }
  const phi = tau2 * T / (emp * 2); // E[1/v] = 2 for lognormal CV 1
  const acc = {}; for (const k of ARMS) acc[k] = { lv: [], pb: 0, pt: 0, mse: 0, top: 0, bot: 0, n: 0, bad: 0 };
  for (let r = 0; r < R; r++) {
    const mu = Array.from({ length: J }, drawMu), v = Array.from({ length: J }, () => Math.exp(sV * u.normal() - sV * sV / 2));
    const sig2 = mu.map((x) => phi * x ** p);
    const W = ones(J, T, (j) => v[j]), X = mu.map((x, j) => Array.from({ length: T }, () => x + Math.sqrt(sig2[j] / v[j]) * (u.gamma(4) - 4) / 2));
    const data = { X, w: W }, Vj = v.map((x) => x * T), V = sum(Vj), ptrue = sum(Vj.map((x, j) => x * mu[j]));
    const m = wmeans(X, W, [...Array(T).keys()]);
    const res = {};
    const grab = (f) => ({ rates: f.rates, lv: f.mu });
    res.vc = grab(E.fitVC(data)); res.vcP = grab(E.fitVC(data, { pooled: true }));
    res.bs = grab(E.fitBS(data));
    res.vcT = grab(E.fitVC(data, { tau: tau2 })); res.vcPT = grab(E.fitVC(data, { pooled: true, tau: tau2 }));
    res.orS = grab(glsFromVar(m, sig2.map((s, j) => s / Vj[j]), tau2));
    const sbar = phi * emp; res.orP = grab(glsFromVar(m, Vj.map((x) => sbar / x), tau2));
    // lvl: noisy index, prior level, ratio units
    const s = mu.map((x) => x * Math.exp(0.3 * u.normal())), lf = levelFit(m, s), mj = lf.m;
    const own = X.map((row, j) => sum(row.map((x) => (x - m[j]) ** 2)) / (T - 1) * v[j]);
    const pp = powerP(own, mj), wj = mj.map((x) => x ** (2 - pp)), wm = mean(wj);
    const fl = E.fitVC({ X: X.map((row, j) => row.map((x) => x / mj[j])), w: ones(J, T, (j) => v[j] * wj[j] / wm) }, { pooled: true });
    res.lvl = { rates: fl.rates.map((x, j) => x * mj[j]), lv: mean(mj.map((x) => x * fl.mu)) };
    // cross-fit over years: weights b from one half, means from the other
    for (const [name, o] of [['xf', undefined], ['xfP', { pooled: true }]]) {
      const A = [...Array(T / 2).keys()], B = A.map((t) => t + T / 2);
      let lv = 0;
      for (const [fit, use] of [[A, B], [B, A]]) {
        const f = E.fitVC({ X: X.map((row) => fit.map((t) => row[t])), w: W.map((row) => fit.map((t) => row[t])) }, o);
        lv += sum(f.b.map((b, j) => b * wmeans([X[j]], [W[j]], use)[0])) / 2;
      }
      res[name] = { rates: null, lv };
    }
    for (const k of ARMS) {
      const a = acc[k], q = res[k]; if (!isFinite(q.lv)) { a.bad++; continue; }
      a.lv.push(q.lv); a.n++;
      if (q.rates) {
        const d = q.rates.map((x, j) => x - mu[j]);
        a.pb += sum(Vj.map((x, j) => x * q.rates[j])) - ptrue; a.pt += ptrue; a.mse += mean(d.map((x) => x * x)) / tau2;
        const ord = mu.map((x, j) => j).sort((i, j) => mu[i] - mu[j]), g = Math.floor(J / 3);
        a.top += mean(ord.slice(J - g).map((j) => d[j])); a.bot += mean(ord.slice(0, g).map((j) => d[j]));
      }
    }
  }
  return { acc, tau2 };
}
const f2 = (x, d = 1) => (x >= 0 ? ' ' : '') + x.toFixed(d);
console.log(`S175 levelnoise-bias: ${R} reps, T = ${T}; bias in % of the level (E mu = 1); MSE(mu^) x 100; premium MSE per cohort in units of tau^2`);
let seed = 175;
for (const fam of ['ln', 'ga']) for (const J of [10, 30]) for (const p of [0, 1, 1.5, 2]) {
  const { acc } = cell(fam, J, p, seed++);
  console.log(`\n== ${fam === 'ln' ? 'lognormal' : 'gamma'} levels, J = ${J}, p = ${p} ==`);
  console.log('arm    level bias% (se)   MSE(level)x100 | premium bias%  cohort MSE/tau2  top-third bias%  bottom-third bias%');
  for (const k of ARMS) {
    const a = acc[k], n = a.n, b = mean(a.lv) - 1, sd = Math.sqrt(mean(a.lv.map((x) => (x - mean(a.lv)) ** 2)));
    const has = a.pt > 0;
    console.log(`${k.padEnd(5)}  ${f2(100 * b)} (${(100 * sd / Math.sqrt(n)).toFixed(1)})      ${(100 * mean(a.lv.map((x) => (x - 1) ** 2))).toFixed(1).padStart(6)}        | ` +
      (has ? `${f2(100 * a.pb / a.pt)}        ${(a.mse / n).toFixed(3)}          ${f2(100 * a.top / n)}            ${f2(100 * a.bot / n)}` : '–') + (a.bad ? `   [${a.bad} non-finite]` : ''));
  }
}
