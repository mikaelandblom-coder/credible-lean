// S148 (Deep Review lead 5): Handbook (30), the multiplicative blend with volumes w·m^(2−p), on the Wisconsin fund.
// Paper §9.3 had not run it. Tariff m = the fitted Tweedie GLM (S97), as fitted (GLM) or with its covariate part shrunk by the
// year-aware γ_Q (S99). Step 3 is the blend of each entity's ratios R = loss/(w·m) toward 1 (collective = volume-weighted mean),
// price = m × blended ratio, with the effective volume ṽ = w·m^e:
//   e = 1      p = 1, expected claims: what S97–S99 did (credOnGLM: X̃ = loss/(w μ̂), volume w μ̂);
//   e = 2 − p̂  the fold's own Tweedie power (p̂ ≈ 1.7, so e ≈ 0.3): Handbook (30) as stated;
//   e = 0      p = 2, exposure only (volume w).
// Each with the layer split (one z per layer, S93's layers) and unsplit (one z on the total). Also the additive step 3 on the
// residuals y − m with volume w ("the steps are additive", paper §9.3). The tariff, γ_Q and p̂ are refitted in each fold.
// A level problem: the collective of ratios weighted by w·m^e is not 1 for e ≠ 1 (the tariff balances total losses, i.e. the
// weights w·m), so 'bal' variants divide by the collective (restoring the training balance).
// Scores as S98/S99 (leave one year out, coverage-weighted): MSE, MAE, Poisson deviance (pool = 100), Gini, pred/act.
// Run: node studies/runs/lgpif-mult.js
'use strict';
const G = require('./lgpif-glm.js'), S = require('./lgpif-glm-shrink.js'), Yr = require('./lgpif-glm-years.js');
const { D, X, pp, FEAT, ALL, fitGLM } = G;
const { rowsOf, shrunk, report } = S;
const { ids, J, w, loss, YEARS, T, L, sum, mbs, q1, fits, Sclaims } = D;
const tot = (v) => sum(v), ALLY = [0, 1, 2, 3, 4];

// Ratio blend with effective volume w·m^e. mu[j][t]: tariff (pure premium per $M).
function blendE(train, mu, e) {
  const v = ids.map((_, j) => train.map((t) => (w[j][t] > 0 ? w[j][t] * mu[j][t] ** e : 0)));
  const R = ids.map((_, j) => train.map((t) => (w[j][t] > 0 ? loss[j][t].map((x) => x / (w[j][t] * mu[j][t])) : Array(L).fill(0))));
  const M = mbs(R, v, null), sp = Array(J).fill(0);
  for (let k = 0; k < L; k++) { const lam = M.Lam[k][k], s = M.S[k][k];
    M.mean.forEach((m, j) => { const z = M.wt[j] > 0 && lam > 0 ? lam / (lam + s / M.wt[j]) : 0; sp[j] += M.mu[k] + z * (m[k] - M.mu[k]); }); }
  const lam = q1(M.Lam), s = q1(M.S), mu0 = sum(M.mu);
  const un = M.mean.map((m, j) => { const z = M.wt[j] > 0 && lam > 0 ? lam / (lam + s / M.wt[j]) : 0; return mu0 + z * (tot(m) - mu0); });
  return { split: sp, unsplit: un, pool: mu0, M, lam, s };
}
// Additive step 3: residuals y − m, volume w; price = m + (collective residual + z (entity mean − collective)).
function blendAdd(train, mu) {
  const v = ids.map((_, j) => train.map((t) => (w[j][t] > 0 ? w[j][t] : 0)));
  const R = ids.map((_, j) => train.map((t) => (w[j][t] > 0 ? [tot(loss[j][t]) / w[j][t] - mu[j][t]] : [0])));
  const M = mbs(R, v, null); return { add: M.pred.map((p) => p[0]), M };
}

const TAR = ['GLM', 'γ_Q'], EXP = ['p=1', 'p̂', 'p=2'];
function fold(train) {
  const rows = rowsOf(train), g = fitGLM(rows, ALL), Y = Yr.yearSpread(train, g.p), gq = Y.all.g;
  const ex = { 'p=1': 1, 'p̂': 2 - g.p, 'p=2': 0 }, out = {};
  for (const [tn, s] of [['GLM', 1], ['γ_Q', gq]]) {
    const f = shrunk(rows, g.b, ALL.map(() => s)), mu = ids.map((_, j) => YEARS.map((_, t) => (X[j][t] ? f(X[j][t]) : NaN)));
    out[tn] = { mu, add: blendAdd(train, mu), by: Object.fromEntries(EXP.map((n) => [n, blendE(train, mu, ex[n])])) };
  }
  return { g, gq, Y, ex, out, S93: fits(train, Sclaims) };
}

// ---- full data: what the exponent does to the credibility factors
{
  const F = fold(ALLY), f3 = (x) => x.toFixed(3);
  console.log(`S148. LGPIF ${J} entities, ${YEARS[0]}–${YEARS[T - 1]}; Tweedie GLM p̂ = ${F.g.p} (volume exponent 2 − p̂ = ${f3(2 - F.g.p)}), γ_Q = ${f3(F.gq)}`);
  { // the GLM's own balance: its intercept score is Σ w m^{1−p}(y − m) = 0, i.e. Σ w m^{2−p}(R − 1) = 0 (Handbook (30)'s volumes)
    const rows = rowsOf(ALLY), m = rows.map((r) => Math.exp(sum(ALL.map((a) => r.x[a] * F.g.b[a]))));
    for (const e of [1, 2 - F.g.p, 0]) console.log(`raw fitted GLM (no intercept reset): w m^${e.toFixed(2)}-weighted mean ratio ${f3(sum(rows.map((r, i) => r.w * m[i] ** e * r.y / m[i])) / sum(rows.map((r, i) => r.w * m[i] ** e)))}`); }
  for (const tn of TAR) {
    const mu = F.out[tn].mu, ms = ids.flatMap((_, j) => ALLY.filter((t) => X[j][t]).map((t) => mu[j][t])).sort((a, b) => a - b), q = (x) => ms[Math.floor(x * (ms.length - 1))];
    console.log(`\ntariff ${tn}: m per $M at the 5 / 50 / 95 / 99.9 % of entity-years: ${[0.05, 0.5, 0.95, 0.999].map((x) => q(x).toFixed(0)).join(' / ')}`);
    console.log('  exponent  λ̂ (total)  ŝ (total)  ṽ at z = ½   z at the 10 / 50 / 90 / 99 % entity by exposure   (volume summed over five years)');
    for (const n of EXP) { const B = F.out[tn].by[n], ord = [...B.M.wt.keys()].filter((j) => B.M.wt[j] > 0).sort((a, b) => w[a].reduce((x, y) => x + y, 0) - w[b].reduce((x, y) => x + y, 0));
      const zs = [0.1, 0.5, 0.9, 0.99].map((x) => { const j = ord[Math.floor(x * (ord.length - 1))]; return f3(B.lam / (B.lam + B.s / B.M.wt[j])); });
      console.log(`  ${n.padEnd(8)} ${B.lam.toPrecision(3).padStart(10)} ${B.s.toPrecision(3).padStart(10)} ${B.M.S[0][0] ? (B.s / B.lam).toPrecision(3).padStart(11) : ''}   ${zs.join(' / ')}`); }
    console.log(`  collective ratio (volume-weighted mean of loss/(w m)) by exponent: ${EXP.map((n) => `${n} ${f3(F.out[tn].by[n].pool)}`).join(', ')}`);
    const A = F.out[tn].add.M; console.log(`  additive  λ̂ ${A.Lam[0][0].toPrecision(3)}, ŝ ${A.S[0][0].toPrecision(3)} (volume w)`);
  }
}

// ---- held out: leave one year out
const recs = [], log = [];
const names = ['pool', 'BS split (no GLM)'];
for (const tn of TAR) { names.push(`${tn} rebal`); for (const n of EXP) names.push(`${tn} ${n} × unsplit`, `${tn} ${n} × split`); for (const n of EXP.slice(1)) names.push(`${tn} ${n} × unsplit bal`, `${tn} ${n} × split bal`); names.push(`${tn} additive`); }
for (let h = 0; h < T; h++) {
  const train = ALLY.filter((t) => t !== h), F = fold(train);
  log.push(`${YEARS[h]}: p̂ ${F.g.p}, γ_Q ${F.gq.toFixed(2)}`);
  ids.forEach((_, j) => { if (!(w[j][h] > 0) || !X[j][h] || !(sum(train.map((t) => w[j][t])) > 0)) return;
    const pred = { pool: F.S93.pool[j], 'BS split (no GLM)': F.S93['split/years'][j] };
    for (const tn of TAR) { const o = F.out[tn], m = o.mu[j][h];
      pred[`${tn} rebal`] = m * o.by['p=1'].pool;
      for (const n of EXP) { pred[`${tn} ${n} × unsplit`] = m * o.by[n].unsplit[j]; pred[`${tn} ${n} × split`] = m * o.by[n].split[j]; }
      for (const n of EXP.slice(1)) { const c = o.by[n].pool; pred[`${tn} ${n} × unsplit bal`] = pred[`${tn} ${n} × unsplit`] / c; pred[`${tn} ${n} × split bal`] = pred[`${tn} ${n} × split`] / c; }
      pred[`${tn} additive`] = m + o.add.add[j]; }
    recs.push({ j, h, v: w[j][h], y: pp(j, h), pred }); });
}
console.log(`\nheld out (leave one year out), ${recs.length} entity-years; per fold: ${log.join('; ')}`);
report(recs, names, 'γ_Q p=1 × split', ['pool', 'γ_Q rebal', 'γ_Q p=1 × split', 'γ_Q p̂ × split', 'γ_Q p=2 × split', 'γ_Q p̂ × split bal', 'γ_Q p=2 × split bal', 'γ_Q additive', 'BS split (no GLM)']);
