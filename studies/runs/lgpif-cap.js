// S112: choosing a large-loss cap by the first-order condition (Finding 66). LGPIF claims (S93's data and moment
// code): each claim Y is capped at c, the cell's capped loss L(c) = Σ min(Y, c), its excess E(c) = X − L(c), its
// count above the cut N(c) = #{Y > c}; all per $M of coverage. One premium form for every rule:
//   P_j = μ_X + z_j (x̄_jL − μ_L)   (experience on capped losses, the excess charged at the collective rate),
// with z_j either Gisler's z_G = (λ_L + λ_LE)/(λ_L + s_L/W_j) (best linear in x̄_L for the total, Gisler 1980) or the
// split cap's z = λ_L/(λ_L + s_L/W_j) (Bühlmann–Straub on the capped losses, the split blend with the top layer at 0).
// Moments: multidimensional BS (lgpif-layers.js mbs) on the cell vector (x_L, x, n), raw (not projected): every
// estimate is a bilinear form in the data, and d/dc L = N, so the fitted MSE curve obeys the Finding's derivative
// identity exactly between claim sizes (checked below by finite differences).
// Cut rules (on the training years only): 'FOC' = argmin of the fitted MSE over the grid; 'given' = 25k and 250k (S93's
// layer bounds); 'CV' = inner leave-one-year-out squared error over the grid (S111's rule, claim cap); 'none' = ∞.
// Held out: leave one year out, coverage-weighted squared error and Poisson deviance on dollars, pool = 100.
// Run: node studies/runs/lgpif-cap.js
'use strict';
const { ids, J, w, claims, YEARS, T, sum, zeros, scale, add } = require('./lgpif-layers.js');
// raw multidimensional BS moments (B&G ch. 7, as lgpif-layers.js mbs without the PSD projection and Z)
function mbs(X, v) {
  const P = X[0][0].length, wt = v.map((r) => sum(r)), act = wt.map((x) => x > 0);
  const mean = X.map((r, j) => (act[j] ? r[0].map((_, k) => sum(r.map((x, t) => v[j][t] * x[k])) / wt[j]) : Array(P).fill(0)));
  let S = zeros(P), df = 0;
  X.forEach((r, j) => { const n = v[j].filter((x) => x > 0).length; if (n < 2) return; df += n - 1;
    r.forEach((x, t) => { if (!(v[j][t] > 0)) return; const d = x.map((y, k) => y - mean[j][k]);
      for (let a = 0; a < P; a++) for (let b = 0; b < P; b++) S[a][b] += v[j][t] * d[a] * d[b]; }); });
  S = scale(S, 1 / df);
  const W = sum(wt), Ja = act.filter(Boolean).length, mu = Array(P).fill(0);
  mean.forEach((m, j) => m.forEach((x, k) => { mu[k] += wt[j] * x / W; }));
  const B = zeros(P);
  mean.forEach((m, j) => { if (!act[j]) return; const d = m.map((x, k) => x - mu[k]);
    for (let a = 0; a < P; a++) for (let b = 0; b < P; b++) B[a][b] += wt[j] / W * d[a] * d[b]; });
  const c = (Ja - 1) / Ja / sum(wt.map((x) => x / W * (1 - x / W)));
  return { S, LamRaw: scale(add(scale(B, Ja / (Ja - 1)), scale(S, Ja / W), -1), c), wt, mean, mu };
}
const GRID = [5e3, 10e3, 15e3, 25e3, 40e3, 60e3, 100e3, 150e3, 250e3, 400e3, 600e3, 1e6, 2e6, 5e6, Infinity];
// claims per cell
const cell = ids.map(() => YEARS.map(() => []));
for (const [j, t, v] of claims) cell[j][t].push(sum(v));
const vec = (c) => ids.map((_, j) => YEARS.map((_, t) => {
  const W = w[j][t]; if (!(W > 0)) return [0, 0, 0];
  let Lc = 0, X = 0, N = 0; for (const y of cell[j][t]) { Lc += Math.min(y, c); X += y; if (y > c) N++; }
  return [Lc / W, X / W, N / W];
}));
const VEC = new Map(GRID.map((c) => [c, vec(c)]));

// fitted moments and premiums at cut c on training years tr
function fit(c, tr) {
  const X = VEC.get(c), v = ids.map((_, j) => YEARS.map((_, t) => (tr.includes(t) ? w[j][t] : 0)));
  const Xtr = X.map((r) => r.map((x, t) => (tr.includes(t) ? x : [0, 0, 0])));
  const m = mbs(Xtr, v), Lm = m.LamRaw, S = m.S, W = m.wt, Wt = sum(W);
  const lL = Lm[0][0], lLX = Lm[0][1], lX = Lm[1][1]; // λ_L, λ_L + λ_LE, λ_tot
  const lXN = Lm[1][2], lLN = Lm[0][2], sL = S[0][0], sLN = S[0][2];
  let mseG = 0, mseS = 0, dG = 0, mseGc = 0, mseSc = 0; const zG = [], zS = [];
  W.forEach((Wj, j) => {
    if (!(Wj > 0)) { zG.push(0); zS.push(0); return; }
    const V = lL + sL / Wj, g = lLX / V, s = lL / V;
    // premiums use λ_L⁺ = max(λ_L, 0) in the capped mean's variance and z clipped to [0, 1] (raw z can exceed 1
    // when λ̂_L + s_L/W < 0); 'clipped' MSE = the fitted MSE of these z
    const Vp = Math.max(lL, 0) + sL / Wj, ev = (z) => lX - 2 * z * lLX + z * z * Vp;
    zG.push(Math.min(1, Math.max(0, lLX / Vp))); zS.push(Math.min(1, Math.max(0, lL / Vp)));
    mseGc += Wj / Wt * ev(zG[j]); mseSc += Wj / Wt * ev(zS[j]);
    mseG += Wj / Wt * (lX - lLX * lLX / V); mseS += Wj / Wt * (lX - s * (2 * lLX - lL));
    dG += Wj / Wt * (-2 * g * (lXN - g * (lLN + sLN / Wj))); // d mseG / dc (raw moments)
  });
  const pred = (z) => m.mean.map((x, j) => m.mu[1] + z[j] * (x[0] - m.mu[0]));
  return { mseG, mseS, dG, mseGc, mseSc, predG: pred(zG), predS: pred(zS), pool: m.mu[1], lam: [lL, lLX - lL, lX - 2 * lLX + lL], sL, mu: m.mu };
}
const pd = (mu, y) => 2 * ((y > 0 ? y * Math.log(y / mu) : 0) - (y - mu));
// held-out score of predictions p (rate per $M) on year h: [coverage-weighted SE, Poisson deviance on dollars]
function score(p, h, tr) {
  let se = 0, dv = 0;
  ids.forEach((_, j) => { const W = w[j][h]; if (!(W > 0) || !(sum(tr.map((t) => w[j][t])) > 0)) return;
    const y = VEC.get(Infinity)[j][h][1]; se += W * (p[j] - y) ** 2; dv += pd(W * Math.max(p[j], 1e-9), W * y); });
  return [se, dv];
}
const fmt = (c) => (c === Infinity ? '∞' : c >= 1e6 ? `${c / 1e6}M` : `${c / 1e3}k`);

// ---- 1. the fitted MSE curve on all five years, and the derivative identity
const all = [0, 1, 2, 3, 4];
console.log(`LGPIF: ${J} entities, ${claims.length} claims; fitted MSE (volume-weighted, (\$ per \$M)²) by cut, all five years:`);
console.log('cut      λ_L        λ_LE       λ_E        s_L        MSE Gisler  MSE split-cap   dMSE_G/dc (identity)   finite diff');
const F = GRID.map((c) => fit(c, all));
GRID.forEach((c, i) => {
  const f = F[i]; let fd = '';
  if (i + 1 < GRID.length && GRID[i + 1] < Infinity) { // finite difference over a small step from c
    const h = c * 1e-4, VC = vec(c + h); VEC.set(c + h, VC); fd = ((fit(c + h, all).mseG - f.mseG) / h).toExponential(3); VEC.delete(c + h); }
  console.log(`${fmt(c).padEnd(7)}  ${f.lam.map((x) => x.toExponential(2).padStart(9)).join('  ')}  ${f.sL.toExponential(2).padStart(9)}  ${f.mseG.toExponential(4).padStart(11)}  ${f.mseS.toExponential(4).padStart(13)}   ${c < Infinity ? f.dG.toExponential(3).padStart(12) : ''.padStart(12)}          ${fd}`);
});
const argmin = (arr, key) => arr.reduce((b, f, i) => (f[key] < arr[b][key] ? i : b), 0);
console.log(`argmin: Gisler ${fmt(GRID[argmin(F, 'mseG')])}, split-cap ${fmt(GRID[argmin(F, 'mseS')])}; clipped (λ_L ≥ 0, z in [0, 1]): Gisler ${fmt(GRID[argmin(F, 'mseGc')])}, split-cap ${fmt(GRID[argmin(F, 'mseSc')])}`);
console.log('clipped fitted MSE minus pool (λ_tot), Gisler / split-cap: ' + GRID.map((c, i) => `${fmt(c)} ${(F[i].mseGc - F[i].lam[0] - 2 * F[i].lam[1] - F[i].lam[2]).toExponential(2)}/${(F[i].mseSc - F[i].lam[0] - 2 * F[i].lam[1] - F[i].lam[2]).toExponential(2)}`).join(', '));

// ---- 2. held out: leave one year out, cut chosen on the training years
const RULES = ['pool', 'none', 'given25k', 'given250k', 'FOC', 'FOCclip', 'CV'];
const KINDS = ['G', 'S'];
const res = {}, perEnt = {};
const key = (r, k) => (r === 'pool' ? 'pool' : `${r}/${k}`);
const keys = ['pool', ...RULES.slice(1).flatMap((r) => KINDS.map((k) => key(r, k)))];
keys.forEach((k) => { res[k] = [0, 0]; perEnt[k] = ids.map(() => 0); });
const chosen = [];
for (let h = 0; h < T; h++) {
  const tr = all.filter((t) => t !== h), Fs = GRID.map((c) => fit(c, tr));
  const cv = KINDS.map((k) => GRID.map((c) => sum(tr.map((g) => { const inner = tr.filter((t) => t !== g), f = fit(c, inner);
    return score(k === 'G' ? f.predG : f.predS, g, inner)[0]; }))));
  const pick = {
    none: KINDS.map(() => GRID.length - 1), given25k: KINDS.map(() => GRID.indexOf(25e3)), given250k: KINDS.map(() => GRID.indexOf(250e3)),
    FOC: [argmin(Fs, 'mseG'), argmin(Fs, 'mseS')], FOCclip: [argmin(Fs, 'mseGc'), argmin(Fs, 'mseSc')], CV: cv.map((a) => a.reduce((b, x, i) => (x < a[b] ? i : b), 0)) };
  chosen.push(`${YEARS[h]}: FOC ${fmt(GRID[pick.FOC[0]])}/${fmt(GRID[pick.FOC[1]])}, FOCclip ${fmt(GRID[pick.FOCclip[0]])}/${fmt(GRID[pick.FOCclip[1]])}, CV ${fmt(GRID[pick.CV[0]])}/${fmt(GRID[pick.CV[1]])}`);
  const add = (k, p) => { const s = score(p, h, tr); res[k][0] += s[0]; res[k][1] += s[1];
    ids.forEach((_, j) => { const W = w[j][h]; if (W > 0 && sum(tr.map((t) => w[j][t])) > 0) perEnt[k][j] += W * (p[j] - VEC.get(Infinity)[j][h][1]) ** 2; }); };
  add('pool', Fs[GRID.length - 1].predG.map(() => Fs[GRID.length - 1].pool));
  for (const r of RULES.slice(1)) KINDS.forEach((k, i) => { const f = Fs[pick[r][i]]; add(key(r, k), k === 'G' ? f.predG : f.predS); });
}
console.log('\nheld out (leave one year out); cut chosen per fold (Gisler / split-cap):\n  ' + chosen.join('\n  '));
console.log('\nrule/z      MSE (pool=100)   Poisson dev (pool=100)   MSE diff to none/same z, % of pool ± entity-clustered SE');
for (const k of keys) {
  let extra = '';
  if (k !== 'pool' && !k.startsWith('none')) {
    const base = `none/${k.split('/')[1]}`, d = perEnt[k].map((x, j) => x - perEnt[base][j]), mD = sum(d) / J;
    const sd = Math.sqrt(sum(d.map((x) => (x - mD) ** 2)) / (J - 1));
    extra = `${(sum(d) / res.pool[0] * 100).toFixed(2).padStart(7)} ± ${(Math.sqrt(J) * sd / res.pool[0] * 100).toFixed(2)}`;
  }
  console.log(`${k.padEnd(12)} ${(res[k][0] / res.pool[0] * 100).toFixed(2).padStart(8)}         ${(res[k][1] / res.pool[1] * 100).toFixed(2).padStart(8)}               ${extra}`);
}
