// Finding-65-style hold-out on the crop data (data and part 1: studies/runs/rma-corn.js; scoring as in
// studies/runs/rma-corn-loyo.js) for Deep Review lead 1 (paper/reviews/2026-12-07-deep-review.md): on RAW data
// with a short history the one-ρ fit (corrBS) breaks down (deviance ~3x the pool's at 5 years), read in paper §9.4
// as "a year effect loads by the year's level, not by σ̂ⱼ; not tested". Test: refit with the shock model
// (Handbook res:shock, res:shock_est): K = (Σₜ aᵢₜaⱼₜ) Cᵢⱼ + δᵢⱼ(sᵢ² / wᵢ* + τ²), shock C that does not shrink with volume.
//   'sh const': C = c·11ᵀ (every county loads on the year's shock equally, in loss-cost points)
//   'sh level': C = κ·m mᵀ (a county loads in proportion to its own level mⱼ: a multiplicative year index)
//   '/pool' one process-noise s² for all counties; '/cty' one per county (truncated at 0).
// Estimators: Ĉᵢⱼ = Σₜ rᵢₜrⱼₜ / Σₜ dᵢⱼₜ (unbiased off the diagonal, res:shock_est), the loading (c or κ) the pooled
// least-squares fit of those over all pairs, sⱼ² from E Σₜ wⱼₜ rⱼₜ² = Cⱼⱼ wⱼ*(1 − Σₜ aⱼₜ²) + sⱼ²(T − 1) given Cⱼⱼ,
// τ̂² from eq. (39) (E.thesisTau), truncated at 0. No hyperparameter is set by hand.
//   'cBS pooled' / 'cBLUP pooled': the one-ρ fit with one noise variance for all counties (fitVC opts.pooled): separates
//   the loading (σ̃ⱼ against constant) from the per-county variances.
// Run: node studies/runs/rma-corn-shock.js [MINJ=30] [WIN=0]
'use strict';
const E = require('../../app/engine.js');
const D = require('./rma-corn.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const MINJ = +(process.argv[2] || 30), WIN = +(process.argv[3] || 0), T = D.T;

function rhoZero(data) {   // corrBS with ρ = 0 (as studies/runs/workerscomp.js)
  const vc = E.fitVC(data), { m, wt } = E.cohortMeans(data);
  const Sig = wt.map((x, i) => wt.map((_, j) => (i === j ? vc.sigma2[i] / x : 0)));
  const t2 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((r, i) => r.map((x, j) => (i === j ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(K, t2);
  return E.blend(m, z, b).rates;
}
// ---- the shock model fitted from data (data.X[j][t], data.w[j][t], every cell observed)
function shockFit(data, mode, sMode, opts) {
  const J = data.X.length, T = data.X[0].length, { m, wt } = E.cohortMeans(data);
  const a = data.w.map((r, j) => r.map((w) => w / wt[j]));
  const r = data.X.map((row, j) => row.map((x) => x - m[j]));
  const A2 = a.map((row) => sum(row.map((x) => x * x)));
  const load = mode === 'const' ? m.map(() => 1) : m;            // loading λⱼ, C = κ λλᵀ
  let num = 0, den = 0;
  for (let i = 0; i < J; i++) for (let k = i + 1; k < J; k++) {
    let S = 0, D = 0;
    for (let t = 0; t < T; t++) { S += r[i][t] * r[k][t]; D += 1 - a[i][t] - a[k][t] + sum(a[i].map((x, s) => x * a[k][s])); }
    const l = load[i] * load[k]; num += l * S; den += l * l * D;
  }
  const kap = Math.max(num / den, 0);
  const Cjj = load.map((l) => kap * l * l);
  const s2c = data.w.map((w, j) => Math.max((sum(w.map((x, t) => x * r[j][t] ** 2)) - Cjj[j] * wt[j] * (1 - A2[j])) / (T - 1), 0));
  const sp = sum(s2c.map((x, j) => (T - 1) * x)) / (J * (T - 1));
  const s2 = sMode === 'pool' ? s2c.map(() => sp) : s2c;
  const Sig = m.map((_, i) => m.map((__, k) => {
    let g = 0; for (let t = 0; t < T; t++) g += a[i][t] * a[k][t];
    return g * kap * load[i] * load[k] + (i === k ? s2[i] / wt[i] : 0);
  }));
  const tau = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((row, i) => row.map((x, k) => (i === k ? x + tau + 1e-12 : x)));
  if (opts && opts.blup) { const D = m.map((_, j) => E.blupWeight(K, tau, j)); return D.map((d) => sum(d.map((x, i) => x * m[i]))); }
  const { b, z } = E.bestBlendWeights(K, tau);
  if (opts && opts.diag) return { kap, tau, zmin: Math.min(...z), zmax: Math.max(...z), sp, sdN: Math.sqrt(kap) };
  return E.blend(m, z, b).rates;
}
const FITS = {
  pool: (d) => E.fitPool(d).rates, own: (d) => E.cohortMeans(d).m, BS: (d) => E.fitBS(d).rates,
  'cBS r=0': rhoZero, cBS: (d) => E.fitVC(d).rates, 'cBS pooled': (d) => E.fitVC(d, { pooled: true }).rates, BLUP: (d) => E.fitBLUP(d).rates,
  'sh const/pool': (d) => shockFit(d, 'const', 'pool'), 'sh const/cty': (d) => shockFit(d, 'const', 'cty'),
  'sh level/pool': (d) => shockFit(d, 'level', 'pool'), 'sh level/cty': (d) => shockFit(d, 'level', 'cty'),
  'cBLUP pooled': (d) => E.fitBLUP(d, { pooled: true }).rates, 'shBLUP const': (d) => shockFit(d, 'const', 'cty', { blup: true }), 'shBLUP level': (d) => shockFit(d, 'level', 'cty', { blup: true }),
};
const names = Object.keys(FITS);
function yearAdjust(X, W) {   // per-state multiplicative year index, from these years only
  const n = X[0].length, idx = Array.from({ length: n }, (_, t) => sum(X.map((r, j) => W[j][t] * r[t])) / sum(W.map((r) => r[t])));
  const mi = sum(idx) / n;
  return X.map((r) => r.map((x, t) => (idx[t] > 0 ? x * mi / idx[t] : x)));
}
const LOSS = { se: (p, y) => (p - y) ** 2, pd: (p, y) => 2 * ((y > 0 ? y * Math.log(y / Math.max(p, 1e-9)) : 0) - (y - p)) };

const big = D.states.map((s, i) => ({ s, js: D.sid.map((x, j) => (x === i ? j : -1)).filter((j) => j >= 0) })).filter((g) => g.js.length >= MINJ);
console.log(WIN ? `fit window: the ${WIN} years before each held-out year (held out ${D.Y0 + WIN}–${D.Y0 + T - 1})` : 'leave one year out (fit on the other 23)');
console.log(`states with ≥ ${MINJ} counties: ${big.map((g) => `${g.s} ${g.js.length}`).join(', ')}`);

const tot = {}, perYear = {};   // key → loss → fit → value; per held-out year for the SE
const info = [];
for (const g of big) {
  const X = g.js.map((j) => D.X0[j]), W = g.js.map((j) => D.W0[j]);
  for (let h = WIN; h < T; h++) {
    const keep = WIN ? [...Array(WIN).keys()].map((i) => h - WIN + i) : [...Array(T).keys()].filter((t) => t !== h);
    const Wf = W.map((r) => keep.map((t) => r[t])), Xr = X.map((r) => keep.map((t) => r[t]));
    const y = X.map((r) => r[h]), w = W.map((r) => r[h]);
    for (const adj of [false, true]) {
      const data = { X: adj ? yearAdjust(Xr, Wf) : Xr, w: Wf };
      if (h === WIN) {
        const vc = E.fitVC(data), bs = E.fitBS(data), dc = shockFit(data, 'const', 'cty', { diag: true }), dl = shockFit(data, 'level', 'cty', { diag: true });
        info.push(`${g.s}${adj ? ' adj' : ' raw'}: BS z ${Math.min(...bs.z).toFixed(2)}–${Math.max(...bs.z).toFixed(2)}, cBS ρ̂ ${vc.rhoRaw.toFixed(3)}; shock const: sd ${Math.sqrt(dc.kap).toFixed(2)} pts, τ̂ ${Math.sqrt(dc.tau).toFixed(2)}, z ${dc.zmin.toFixed(2)}–${dc.zmax.toFixed(2)}; shock level: sd ${(100 * Math.sqrt(dl.kap)).toFixed(0)}% of level, τ̂ ${Math.sqrt(dl.tau).toFixed(2)}, z ${dl.zmin.toFixed(2)}–${dl.zmax.toFixed(2)}`);
      }
      const R = names.map((n) => FITS[n](data));
      for (const rel of [false, true]) {
        const key = `${adj ? 'adj' : 'raw'} ${rel ? 'rel' : 'abs'}`;
        tot[key] = tot[key] || { se: names.map(() => 0), pd: names.map(() => 0) };
        perYear[key] = perYear[key] || { se: names.map(() => Array(T).fill(0)), pd: names.map(() => Array(T).fill(0)) };
        R.forEach((r, i) => {
          const gsc = rel ? sum(w.map((x, j) => x * y[j])) / sum(w.map((x, j) => x * r[j])) : 1;
          for (const L of ['se', 'pd']) {
            const v = sum(r.map((x, j) => w[j] * LOSS[L](gsc * x, y[j])));
            tot[key][L][i] += v; perYear[key][L][i][h] += v;
          }
        });
      }
    }
  }
}
console.log(info.join('\n'));
const sd = (a) => { const m = sum(a) / a.length; return Math.sqrt(sum(a.map((x) => (x - m) ** 2)) / (a.length - 1)); };
const iBS = names.indexOf('BS');
for (const L of ['se', 'pd']) {
  console.log(`\n${L === 'se' ? 'squared error' : 'Poisson deviance'}, liability-weighted, all states and held-out years, pool = 100;  (± SE of the difference to BS, years as replicates)`);
  console.log('             ' + names.map((n) => n.padStart(15)).join(''));
  for (const key in tot) {
    const p = tot[key][L][0];
    console.log(`  ${key}    ` + names.map((n, i) => {
      const d = perYear[key][L][i].map((v, t) => v - perYear[key][L][iBS][t]).slice(WIN);
      return `${(100 * tot[key][L][i] / p).toFixed(1)} ±${(100 * Math.sqrt(d.length) * sd(d) / p).toFixed(1)}`.padStart(15);
    }).join(''));
  }
}
