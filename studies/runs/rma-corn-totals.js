// S113: totals over neighbouring counties (external review, lead 4; PLAN "Parked" crop entry). Finding 65 and S107:
// the distance correlation of county noise cannot pay on next year's county rates (level share small). For a total
// over a cluster of neighbours the correlation does not average out: Var(Σ eⱼ) = Σ Var eⱼ · (1 + r̄(n_eff − 1))
// (ProbabilityTheory.variance_sum_eq_of_correlation_eq, n_eff = (Σ sd)²/Σ Var). Here, on the crop data:
//   * realized: held-out year's dollar prediction errors eⱼ = wⱼ(p̂ⱼ − yⱼ)/100 (w = that year's liability), clusters
//     = each county with its neighbours in the same state (RMA's circle, border or corner), inflation
//     A = Σ_c (Σ_{j∈c} eⱼ)² / Σ_c Σ_{j∈c} eⱼ²  (1 if the errors were uncorrelated);
//   * model: the same ratio for next year's noise under the fitted distance correlation (dist, S107), with its
//     cluster-mean r̄ and n_eff;
//   * point prediction of the total: Σ_c (Σ eⱼ)² for the dist BLUP against BS (does the correlation pay there?).
// Scoring "raw": dollar errors as they are (the state's year effect included). "given the state's year": the
// predictions rescaled so the state's predicted total equals its actual (S107's relativities): local correlation
// only. Fits on the data with each state's year index divided out (fit years only), as S107.
// Run: node studies/runs/rma-corn-totals.js [MINJ=30] [WIN=0]
'use strict';
const E = require('../../app/engine.js');
const D = require('./rma-corn.js');
const { distFit, adjustAll, nbr } = require('./rma-corn-dist.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const MINJ = +(process.argv[2] || 30), WIN = +(process.argv[3] || 0), T = D.T, C = D.C;

const big = D.states.map((s, i) => ({ s, js: D.sid.map((x, j) => (x === i ? j : -1)).filter((j) => j >= 0) })).filter((g) => g.js.length >= MINJ);
for (const g of big) {
  g.dist = g.js.map((i) => g.js.map((k) => D.km(C[i], C[k])));
  const loc = new Map(g.js.map((j, a) => [j, a]));
  g.cl = g.js.map((j, a) => [a, ...[...nbr[j]].filter((k) => loc.has(k)).map((k) => loc.get(k))]).filter((c) => c.length >= 2);
}
const ncl = big.flatMap((g) => g.cl.map((c) => c.length)).sort((a, b) => a - b);
console.log(WIN ? `fit window: the ${WIN} years before each held-out year` : 'leave one year out (fit on the other 23)');
console.log(`states with ≥ ${MINJ} counties: ${big.length}; clusters (county + same-state neighbours): ${ncl.length}, size median ${ncl[ncl.length >> 1]}, range ${ncl[0]}–${ncl[ncl.length - 1]}`);

const RULES = ['BS', 'dist BLUP'];
const acc = {};   // acc[scoring][rule] = { tot: per-year Σ_c (Σe)², ind: per-year Σ_c Σe², cty: per-year Σ_j e_j² }
const model = { num: 0, den: 0, rbar: [], neff: [] };
for (const sc of ['raw', 'state year']) { acc[sc] = {}; for (const r of RULES) acc[sc][r] = { tot: Array(T).fill(0), ind: Array(T).fill(0), cty: Array(T).fill(0) }; }

for (let h = WIN; h < T; h++) {
  const keep = WIN ? [...Array(WIN).keys()].map((i) => h - WIN + i) : [...Array(T).keys()].filter((t) => t !== h);
  const Wall = C.map((c) => keep.map((t) => c.w[t])), Xall = adjustAll(keep);
  for (const g of big) {
    const data = { X: g.js.map((j) => Xall[j]), w: g.js.map((j) => Wall[j]) };
    const y = g.js.map((j) => C[j].X[h]), w = g.js.map((j) => C[j].w[h]);
    const df = distFit(data, g.dist);
    const pred = { BS: E.fitBS(data).rates, 'dist BLUP': df.blup };
    for (const sc of ['raw', 'state year']) for (const r of RULES) {
      let p = pred[r];
      if (sc === 'state year') { const k = sum(w.map((x, j) => x * y[j])) / sum(w.map((x, j) => x * p[j])); p = p.map((x) => k * x); }
      const e = p.map((x, j) => w[j] * (x - y[j]) / 100);
      const A = acc[sc][r];
      for (const c of g.cl) { A.tot[h] += sum(c.map((a) => e[a])) ** 2; A.ind[h] += sum(c.map((a) => e[a] ** 2)); }
      A.cty[h] += sum(e.map((x) => x * x));
    }
    // model: next year's noise in dollars, cov_ij = σ̃ᵢσ̃ⱼρᵢⱼ√(wᵢwⱼ)/100², ρ the fitted distance correlation
    const sg = df.sigma2.map(Math.sqrt), par = df.par;
    const rho = (a, b) => (a === b ? 1 : par.a + par.b * Math.exp(-g.dist[a][b] / par.R));
    for (const c of g.cl) {
      const s = c.map((a) => sg[a] * Math.sqrt(w[a]) / 100);
      let num = 0, off = 0, offw = 0;
      for (const a of c) for (const b of c) { const v = s[c.indexOf(a)] * s[c.indexOf(b)]; num += v * rho(a, b); if (a !== b) { off += v * rho(a, b); offw += v; } }
      const den = sum(s.map((x) => x * x));
      model.num += num; model.den += den; model.rbar.push(off / offw); model.neff.push(sum(s) ** 2 / den);
    }
  }
}

const sd = (a) => { const m = sum(a) / a.length; return Math.sqrt(sum(a.map((x) => (x - m) ** 2)) / (a.length - 1)); };
const med = (a) => { const s = [...a].sort((x, y) => x - y); return s[s.length >> 1]; };
const yrs = (a) => a.slice(WIN);
console.log('\ninflation of a cluster total, A = Σ_c (Σ eⱼ)² / Σ_c Σ eⱼ² (1 = uncorrelated errors), held out; ± SE by jackknife over years');
for (const sc of ['raw', 'state year']) {
  const row = RULES.map((r) => {
    const A = acc[sc][r], tt = yrs(A.tot), ii = yrs(A.ind), n = tt.length;
    const est = sum(tt) / sum(ii);
    const jk = tt.map((_, k) => (sum(tt) - tt[k]) / (sum(ii) - ii[k]));
    const se = Math.sqrt((n - 1) / n * sum(jk.map((x) => (x - sum(jk) / n) ** 2)));
    return `${r} ${est.toFixed(2)} ±${se.toFixed(2)}`;
  });
  console.log(`  ${sc.padEnd(11)} ${row.join('   ')}`);
}
console.log(`model (dist fit, next year's noise only): A = ${(model.num / model.den).toFixed(2)}; per cluster r̄ median ${med(model.rbar).toFixed(2)}, n_eff median ${med(model.neff).toFixed(2)} (1 + r̄(n_eff − 1) = ${(1 + med(model.rbar) * (med(model.neff) - 1)).toFixed(2)})`);
console.log('\ndist BLUP against BS, squared dollar error (BS = 100); ± SE of the difference, years as replicates');
for (const sc of ['raw', 'state year']) {
  const f = (k) => { const a = yrs(acc[sc]['dist BLUP'][k]), b = yrs(acc[sc].BS[k]), d = a.map((x, i) => x - b[i]); return `${(100 * sum(a) / sum(b)).toFixed(1)} ±${(100 * Math.sqrt(d.length) * sd(d) / sum(b)).toFixed(1)}`; };
  console.log(`  ${sc.padEnd(11)} county rates ${f('cty')}   cluster totals ${f('tot')}`);
}
