// The variance blend on real data (S86 follow-up). corrBS blends each cohort's noise variance with the pooled one,
// σ̃ⱼ² = ζⱼσ̂ⱼ² + (1 − ζⱼ)σ̂², ζⱼ = β²/(β² + Wⱼ) (S17). On the workers' compensation classes it trusts almost every
// class (ζⱼ ≈ 1), because Wⱼ, the noise of σ̂ⱼ², is estimated from the class's own residuals and scales like
// σ̂ⱼ⁴: a class whose σ̂ⱼ² is low by chance (all zeros: σ̂ⱼ² = Wⱼ = 0) looks precise exactly when it is wrong.
// Alternative: Wⱼ from the pooled model, Wⱼ = σ̂⁴ · 2/(T − 1) · (1 + κ̂/w̄ⱼ), one excess kurtosis per unit volume κ̂
// (a compound-Poisson cell of volume w has excess kurtosis ∝ 1/w), pooled from the classes' own ratios
// rⱼ = Wⱼ(T − 1)/(2σ̂ⱼ⁴) as the mean of w̄ⱼ(rⱼ − 1) over classes with σ̂ⱼ² > 0. β², ζⱼ, ρ̂, τ̂² as in corrBS.
// Run: node studies/runs/workerscomp-varW.js
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const rows = fs.readFileSync(path.join(__dirname, '../data/workerscomp.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('CL')).map((l) => l.split(',').map(Number));
const cls = [...new Set(rows.map((r) => r[0]))].sort((a, b) => a - b), T = 7;
const X = cls.map(() => Array(T).fill(0)), W = cls.map(() => Array(T).fill(0));
for (const [c, y, pr, loss] of rows) { const j = cls.indexOf(c); W[j][y - 1] = pr / 1e6; X[j][y - 1] = pr > 0 ? 100 * loss / pr : 0; }
const cut = (a, t0, t1) => a.map((r) => r.slice(t0, t1));
const q = (a, p) => { const s = [...a].sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const qs = (a, d = 2) => [0, 0.1, 0.5, 0.9, 1].map((p) => q(a, p).toFixed(d)).join(' / ');

// corrBS on given σ̃ⱼ² (ρ̂ by the pooled moment equation, τ̂² by the thesis estimator on Σ̂); rho0 forces ρ = 0.
function blendOn(data, s2, rho0) {
  const { m, wt } = E.cohortMeans(data), J = m.length, T = data.X[0].length, sd = s2.map(Math.sqrt);
  let qn = 0, qa = 0; const S = [];
  for (let i = 0; i < J; i++) { S.push([]); for (let j = 0; j < J; j++) {
    let s = 0, qq = 0;
    for (let t = 0; t < T; t++) { const c = Math.sqrt(data.w[i][t] * data.w[j][t]); s += c; qq += c * (data.X[i][t] - m[i]) * (data.X[j][t] - m[j]); }
    S[i].push(s); if (j > i) { qn += qq; qa += sd[i] * sd[j] * ((T - 2) + s * s / (wt[i] * wt[j])); }
  } }
  const rho = rho0 ? 0 : Math.min(Math.max(qn / qa, 0), 1 - 1e-9);
  const Sig = S.map((row, i) => row.map((x, j) => (i === j ? s2[i] / wt[i] : rho * sd[i] * sd[j] * x / (wt[i] * wt[j]))));
  const t2 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((row, i) => row.map((x, j) => (i === j ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(K, t2);
  return { rates: E.blend(m, t2 > 0 ? z : z.map(() => 0), b).rates, z, rho };
}
function pooledW(data) {
  const p = E.vcEstimate(data), { wt } = E.cohortMeans(data), J = wt.length, T = data.X[0].length;
  const wbar = wt.map((x) => x / T), c = 2 / (T - 1);
  const ok = p.own.map((s, j) => j).filter((j) => p.own[j] > 0);
  const kap = Math.max(0, sum(ok.map((j) => wbar[j] * (p.W[j] / (c * p.own[j] ** 2) - 1))) / ok.length);
  const Wm = wbar.map((wb) => p.pooled ** 2 * c * (1 + kap / wb));
  const between = Math.max(0, sum(p.own.map((x) => (x - p.pooled) ** 2)) / (J - 1) - sum(Wm) / J);
  const zeta = Wm.map((x) => (between > 0 ? between / (between + x) : 0));
  return { s2: p.own.map((x, j) => zeta[j] * x + (1 - zeta[j]) * p.pooled), zeta, kap, between, p };
}
const FITS = {
  pool: (d) => E.fitPool(d).rates, BS: (d) => E.fitBS(d).rates, cBS: (d) => E.fitVC(d).rates,
  'cBS rho=0': (d) => blendOn(d, E.vcEstimate(d).s2, true).rates,
  'pooled W': (d) => blendOn(d, pooledW(d).s2, false).rates,
  'pooled W rho=0': (d) => blendOn(d, pooledW(d).s2, true).rates,
};

{
  const data = { X, w: W }, r = pooledW(data), { wt, m } = E.cohortMeans(data), vc = E.fitVC(data), bs = E.fitBS(data);
  const ownZeta = r.p.zeta, pw = blendOn(data, r.s2, false);
  console.log(`own Wⱼ:    β² ${r.p.between.toExponential(3)}, ζⱼ ${qs(ownZeta)}`);
  console.log(`pooled Wⱼ: κ̂ ${r.kap.toFixed(1)} ($M payroll a year), β² ${r.between.toExponential(3)}, ζⱼ ${qs(r.zeta)}, ρ̂ ${pw.rho.toFixed(3)}`);
  console.log('smallest classes: payroll, own mean | ζ own-W → pooled-W | σ̃² | rate BS, cBS, pooled W');
  for (const j of [...wt.keys()].sort((a, b) => wt[a] - wt[b]).slice(0, 8))
    console.log(`  class ${String(cls[j]).padStart(3)} $${wt[j].toFixed(1).padStart(5)}M ${m[j].toFixed(2).padStart(6)} | ${ownZeta[j].toFixed(2)} → ${r.zeta[j].toFixed(2)} | ${vc.sigma2[j].toFixed(1)} → ${r.s2[j].toFixed(1)} | ${bs.rates[j].toFixed(2)} ${vc.rates[j].toFixed(2)} ${pw.rates[j].toFixed(2)}`);
}

// Target from a variance function instead of the pooled σ̂²: σⱼ² ≈ φ μⱼᵖ (the class's variance follows its level;
// VarianceFunction.lean, distribution layer). p̂, φ̂ by payroll-weighted least squares of log σ̂ⱼ² on log μ̂ⱼ
// (classes with σ̂ⱼ², μ̂ⱼ > 0), μ at BS's rate (never 0). Each σ̂ⱼ² is blended with its own target gⱼ = φ̂ rⱼᵖ̂:
// ζⱼ = β²/(β² + Wⱼ) with Wⱼ = gⱼ² · 2/(T − 1) (pooled-model noise) and β² the spread of σ̂ⱼ²/gⱼ around 1, scaled.
function varFn(data) {
  const p = E.vcEstimate(data), { m, wt } = E.cohortMeans(data), T = data.X[0].length, c = 2 / (T - 1), r = E.fitBS(data).rates;
  const ok = m.map((x, j) => j).filter((j) => p.own[j] > 0 && m[j] > 0);
  const lx = ok.map((j) => Math.log(m[j])), ly = ok.map((j) => Math.log(p.own[j])), lw = ok.map((j) => wt[j]);
  const sw = sum(lw), mx = sum(lx.map((x, i) => lw[i] * x)) / sw, my = sum(ly.map((y, i) => lw[i] * y)) / sw;
  const pw = sum(lx.map((x, i) => lw[i] * (x - mx) * (ly[i] - my))) / sum(lx.map((x, i) => lw[i] * (x - mx) ** 2));
  const lphi = my - pw * mx, g = r.map((x) => Math.exp(lphi) * Math.pow(x, pw));
  const rel = p.own.map((x, j) => x / g[j]), J = rel.length;
  const b2 = Math.max(0, sum(rel.map((x) => (x - 1) ** 2)) / (J - 1) - c);   // relative spread minus relative noise
  const zeta = g.map(() => (b2 > 0 ? b2 / (b2 + c) : 0));
  return { s2: p.own.map((x, j) => zeta[j] * x + (1 - zeta[j]) * g[j]), p: pw, phi: Math.exp(lphi), b2, zeta, g };
}
FITS['var fn'] = (d) => blendOn(d, varFn(d).s2, false).rates;
FITS['var fn rho=0'] = (d) => blendOn(d, varFn(d).s2, true).rates;
{
  const data = { X, w: W }, v = varFn(data), { wt, m } = E.cohortMeans(data), vr = blendOn(data, v.s2, false);
  console.log(`variance function: p̂ ${v.p.toFixed(2)}, φ̂ ${v.phi.toFixed(2)}, relative spread β² ${v.b2.toFixed(2)}, ζ ${v.zeta[0].toFixed(2)}`);
  for (const j of [...wt.keys()].sort((a, b) => wt[a] - wt[b]).slice(0, 8))
    console.log(`  class ${String(cls[j]).padStart(3)} own ${m[j].toFixed(2).padStart(6)}: target ${v.g[j].toFixed(1)}, σ̃² ${v.s2[j].toFixed(1)}, z ${vr.z[j].toFixed(2)}, rate ${vr.rates[j].toFixed(2)}`);
}
const names = Object.keys(FITS), tot = names.map(() => [0, 0]);
for (const k of [3, 4, 5, 6]) {
  const fit = { X: cut(X, 0, k), w: cut(W, 0, k) }, wtk = E.cohortMeans(fit).wt, med = q(wtk, 0.5), y = X.map((r) => r[k]);
  names.forEach((n, i) => {
    const R = FITS[n](fit);
    [false, true].forEach((small, s) => {
      const w = W.map((r, j) => (!small || wtk[j] < med ? r[k] : 0));
      tot[i][s] += sum(R.map((x, j) => w[j] * (x - y[j]) ** 2)) / sum(w);
    });
  });
}
console.log('\nheld out (fit years 1..k, predict k + 1, k = 3..6, summed), payroll-weighted MSE relative to pool: all | small classes');
names.forEach((n, i) => console.log(`  ${n.padEnd(15)} ${(100 * tot[i][0] / tot[0][0]).toFixed(1).padStart(6)} | ${(100 * tot[i][1] / tot[0][1]).toFixed(1).padStart(6)}`));
