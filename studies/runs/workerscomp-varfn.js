// S91: a variance function for the per-class noise variances on workers' comp (S86–S90). Each cell has
// Var Xⱼₜ = σⱼ²/wⱼₜ (wⱼₜ = payroll); the two-parameter model is σⱼ² = φ·μⱼᵖ (Taylor / Tweedie power law,
// literature §10ab: Frees et al. 2001 find "larger PP varies more"; S87: p̂ = 1.09). μⱼ is taken at BS's rate
// (credibility-shrunk, never 0), so the 3 loss-free classes get a positive σⱼ² and no zero rate.
// Estimation of (φ, p), moments only: E σ̂ⱼ² = σⱼ² (eq. (41) per class), so the estimating equations of a
// log-link gamma GLM of σ̂ⱼ² on log rⱼ with weights nⱼ − 1 (McCullagh & Nelder §10.5, joint mean–dispersion
// modelling; unbiased equations whatever the noise law):
//   Σⱼ (nⱼ − 1)(σ̂ⱼ²/gⱼ − 1) = 0,   Σⱼ (nⱼ − 1)(σ̂ⱼ²/gⱼ − 1) log rⱼ = 0,   gⱼ = φ rⱼᵖ.
// Zero σ̂ⱼ² (all-zero classes) enter as they are: no log of 0 (unlike S87's log–log regression, which drops them).
// Fits compared (held out, fit years 1..k, predict k + 1, k = 2..6; paired class bootstrap as S90):
//   VF       σ̃ⱼ² = gⱼ (two parameters, no per-class variance); VF p=1 the same with p fixed at 1 (φ̂ only),
//   VF κ     the S89 variance blend with target gⱼ: ζⱼ = β²/(β² + Wⱼ), Wⱼ with the volume term Cⱼκ̄,
// against BS (one σ̂²), cBS (corrBS default, own-data Wⱼ) and the S89/S90 fits. ρ̂, τ̂² as corrBS (blendOn).
// Run: node studies/runs/workerscomp-varfn.js [resamples]
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const K = require('./vc-kappa-lib.js');
const B = +(process.argv[2] || 4000);
const sum = (a) => a.reduce((s, x) => s + x, 0);
const rows = fs.readFileSync(path.join(__dirname, '../data/workerscomp.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('CL')).map((l) => l.split(',').map(Number));
const cls = [...new Set(rows.map((r) => r[0]))].sort((a, b) => a - b), T = 7, J = cls.length;
const X = cls.map(() => Array(T).fill(0)), W = cls.map(() => Array(T).fill(0));
for (const [c, y, pr, loss] of rows) { const j = cls.indexOf(c); W[j][y - 1] = pr / 1e6; X[j][y - 1] = pr > 0 ? 100 * loss / pr : 0; }
const cut = (a, t0, t1) => a.map((r) => r.slice(t0, t1));
const q = (a, p) => { const s = [...a].sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const qs = (a, d = 2) => [0, 0.1, 0.5, 0.9, 1].map((p) => q(a, p).toFixed(d)).join(' / ');

/** (φ̂, p̂) from the gamma estimating equations; s2 the classes' σ̂ⱼ², r the covariate (> 0), a the weights. */
function powerFit(s2, r, a) {
  const ok = s2.map((v, j) => j).filter((j) => Number.isFinite(s2[j]) && r[j] > 0 && a[j] > 0), lr = r.map(Math.log);
  const phiOf = (p) => sum(ok.map((j) => a[j] * s2[j] * Math.exp(-p * lr[j]))) / sum(ok.map((j) => a[j]));
  const h = (p) => { const f = phiOf(p); return sum(ok.map((j) => a[j] * (s2[j] / (f * Math.exp(p * lr[j])) - 1) * lr[j])); };
  let lo = -2, hi = 4;                                  // h decreases in p (score of a log-link GLM)
  if (h(lo) < 0 || h(hi) > 0) { const p = h(lo) < 0 ? lo : hi; return { p, phi: phiOf(p), clipped: true }; }
  for (let i = 0; i < 100; i++) { const m = (lo + hi) / 2; if (h(m) > 0) lo = m; else hi = m; }
  const p = (lo + hi) / 2;
  return { p, phi: phiOf(p), clipped: false };
}
/** The variance-function target gⱼ = φ̂ rⱼᵖ̂ on the data's years (r = BS rate). */
function vfTarget(data, info, pFix) {
  const st = data.X.map((x, j) => K.classStats(x, data.w[j])), r = E.fitBS(data).rates;
  const f = pFix === undefined ? powerFit(st.map((s) => (s.n > 1 ? s.s2 : NaN)), r, st.map((s) => s.n - 1))
    : { p: pFix, phi: sum(st.map((s, j) => (s.n > 1 ? (s.n - 1) * s.s2 / Math.pow(r[j], pFix) : 0))) / sum(st.map((s) => (s.n > 1 ? s.n - 1 : 0))) };
  if (info) Object.assign(info, f, { st, r });
  return r.map((x) => f.phi * Math.pow(x, f.p));
}
const FITS = Object.assign({}, K.FITS, {
  VF: (d) => K.blendOn(d, vfTarget(d)).rates,
  'VF p=1': (d) => K.blendOn(d, vfTarget(d, null, 1)).rates,
  'VF κ': (d) => K.blendOn(d, K.kappaFit(d, vfTarget).s2).rates,
});
const names = Object.keys(FITS);

// Full data: the fitted law, how well it describes the classes, and the smallest classes.
{
  const data = { X, w: W }, info = {}, g = vfTarget(data, info), { wt, m } = E.cohortMeans(data);
  const st = info.st, y = st.map((s, j) => s.s2 / g[j]);
  // relative spread of σ̂ⱼ²/gⱼ around 1 against its normal-theory noise Aⱼ (S87's comparison), payroll-weighted
  const spread = sum(y.map((v, j) => wt[j] * (v - 1) ** 2)) / sum(wt), noise = sum(st.map((s, j) => wt[j] * s.A)) / sum(wt);
  // cross-fitted p (σ̂² from even years against the BS rate from odd years, and vice versa; Finding 35 channel)
  const half = (ts) => ({ X: X.map((r) => ts.map((t) => r[t])), w: W.map((r) => ts.map((t) => r[t])) });
  const ev = half([0, 2, 4, 6]), od = half([1, 3, 5]);
  const sE = ev.X.map((x, j) => K.classStats(x, ev.w[j])), sO = od.X.map((x, j) => K.classStats(x, od.w[j]));
  const pA = powerFit(sE.map((s) => s.s2), E.fitBS(od).rates, sE.map((s) => s.n - 1)).p;
  const pB = powerFit(sO.map((s) => s.s2), E.fitBS(ev).rates, sO.map((s) => s.n - 1)).p;
  const vk = K.kappaFit(data, vfTarget);
  console.log(`all 7 years: p̂ ${info.p.toFixed(3)}, φ̂ ${info.phi.toFixed(2)}${info.clipped ? ' (clipped)' : ''}; cross-fitted p̂ ${pA.toFixed(2)} (σ̂² even years) / ${pB.toFixed(2)} (odd)`);
  console.log(`σ̂ⱼ²/gⱼ quantiles 0/10/50/90/100%: ${qs(y)}; payroll-weighted mean square of (σ̂ⱼ²/gⱼ − 1) ${spread.toFixed(2)} against noise ${noise.toFixed(2)}`);
  console.log(`VF κ blend: β² (relative) ${vk.beta2.toFixed(3)}, κ̄ ${vk.kappa.toExponential(2)}, ζⱼ quantiles ${qs(vk.zeta)}`);
  const vc = E.fitVC(data), bs = E.fitBS(data), vf = K.blendOn(data, g);
  console.log('smallest classes: payroll, own mean | σ² cBS, VF | rate BS, cBS, VF');
  for (const j of [...wt.keys()].sort((a, b) => wt[a] - wt[b]).slice(0, 8))
    console.log(`  class ${String(cls[j]).padStart(3)} $${wt[j].toFixed(1).padStart(5)}M ${m[j].toFixed(2).padStart(6)} | ${vc.sigma2[j].toFixed(1).padStart(6)} ${g[j].toFixed(1).padStart(6)} | ${bs.rates[j].toFixed(2)} ${vc.rates[j].toFixed(2)} ${vf.rates[j].toFixed(2)}`);
  console.log(`fold p̂ (fit years 1..k): ${[2, 3, 4, 5, 6].map((k) => { const o = {}; vfTarget({ X: cut(X, 0, k), w: cut(W, 0, k) }, o); return `k=${k} ${o.p.toFixed(2)}`; }).join(', ')}`);
}

// Held out, paired class bootstrap (as S90).
const folds = [2, 3, 4, 5, 6], err = names.map(() => []), wts = [], small = [];
for (const k of folds) {
  const fit = { X: cut(X, 0, k), w: cut(W, 0, k) }, wtk = fit.w.map(sum), med = [...wtk].sort((a, b) => a - b)[Math.floor(J / 2)];
  wts.push(W.map((r) => r[k])); small.push(wtk.map((x) => x < med));
  names.forEach((n, i) => { const R = FITS[n](fit); err[i].push(R.map((x, j) => W[j][k] * (x - X[j][k]) ** 2)); });
}
const score = (i, idx, sub) => sum(folds.map((_, f) => {
  const use = idx.filter((j) => !sub || small[f][j]);
  return sum(use.map((j) => err[i][f][j])) / sum(use.map((j) => wts[f][j]));
}));
const rr = E.rng(5), all = [...Array(J).keys()];
const boots = Array.from({ length: B }, () => Array.from({ length: J }, () => Math.floor(rr() * J)));
const iBS = names.indexOf('BS');
const report = (i, ref, sub) => {
  const pt = score(i, all, sub) / score(ref, all, sub), bs = boots.map((idx) => score(i, idx, sub) / score(ref, idx, sub));
  const pf = folds.map((_, f) => { const use = all.filter((j) => !sub || small[f][j]); return sum(use.map((j) => err[i][f][j])) / sum(use.map((j) => err[ref][f][j])); });
  return `${(100 * pt).toFixed(1).padStart(6)}  [${(100 * q(bs, 0.05)).toFixed(1)}, ${(100 * q(bs, 0.95)).toFixed(1)}]  P ${(bs.filter((x) => x < 1).length / B).toFixed(2)}  | ${pf.map((x) => (100 * x).toFixed(0)).join(' ')}`;
};
for (const sub of [false, true]) {
  console.log(`\n${sub ? 'small classes (below the median payroll of the fit years)' : 'all classes'}: relative to BS, 90% paired class-bootstrap interval, P(beats BS), per-fold ratios k = 2..6`);
  names.forEach((n, i) => { if (i !== iBS) console.log(`  ${n.padEnd(9)} ${report(i, iBS, sub)}`); });
  console.log(`  VF vs cBS ${report(names.indexOf('VF'), names.indexOf('cBS'), sub)}`);
}
const iVF = names.indexOf('VF'), d = all.map((j) => sum(folds.map((_, f) => (err[iBS][f][j] - err[iVF][f][j]) / sum(wts[f])))), tot = sum(d);
const ord = [...all].sort((a, b) => d[a] - d[b]), fmt = (js) => js.map((j) => `${cls[j]} ($${sum(W[j]).toFixed(0)}M, ${(100 * d[j] / Math.abs(tot)).toFixed(0)}%)`).join(', ');
console.log(`\nVF − BS, all classes summed over folds (share of |total|): largest losses ${fmt(ord.slice(0, 5))}; largest gains ${fmt(ord.slice(-3).reverse())}`);
