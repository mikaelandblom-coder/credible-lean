// S97 (PLAN "The variance blend's root issue" (c)): does credibility beat the standard approach on real data?
// Wisconsin Local Government Property Insurance Fund (Frees, Loss Data Analytics), the data, layers and moment code
// of lgpif-layers.js (S93). Standard approach: a Tweedie GLM with covariates (log link, pure premium per $M of
// coverage, prior weight = coverage, i.e. offset log coverage), refitted in every held-out fold; covariates entity
// type (Misc = base), log coverage, log deductible, Fire5, alarm credit (AC00 = base), no-claim credit. Tweedie
// power p by profile likelihood per fold (Dunn & Smyth series density; p is only a fitting device here, the
// credibility step uses no distribution). Credibility on top (Ohlsson 2008; B&G 2005 §8): each entity's experience
// relative to its GLM prediction, X̃ = loss / (w·μ̂), volume ṽ = w·μ̂ (expected loss), blended with S93's moment code
// (multidimensional BS, Ŝ within, Λ̂ between, PSD; collective = ṽ-weighted mean relativity, which also rebalances
// the GLM); the price is μ̂ × blended relativity. Variants: unsplit (one z on the total), split (one z per layer),
// matrix (joint Z over layers), band split / band matrix (size bands), noise Ŝ from the years or from the claims.
// References: pool and S93's no-covariate blends; the fund's own premium rescaled to the training losses.
// Scores (leave one year out, coverage-weighted, all held-out entity-years pooled): MSE and MAE (pool = 100),
// pred/act overall and by quintile of the prediction (auto-calibration, Wüthrich 2023), Gini of the ordered Lorenz
// curve (Frees, Meyers & Cummings 2011) with coverage as base (segmentation) and with the GLM as base (does the
// experience add ranking beyond the covariates); entity-clustered SEs (paired, and a bootstrap for Gini).
// Run: node studies/runs/lgpif-glm.js
'use strict';
const D = require('./lgpif-layers.js');
const { pol, ids, J, w, loss, lossB, claims, YEARS, T, L, sum, zeros, mbs, q1, fits, Sclaims } = D;
const tot = (v) => sum(v);

// ---- covariates per entity-year (null where the entity is absent)
const TYPES = ['TypeCity', 'TypeCounty', 'TypeSchool', 'TypeTown', 'TypeVillage'];
const FEAT = ['1', ...TYPES, 'LnCoverage', 'lnDeduct', 'Fire5', 'AC05', 'AC10', 'AC15', 'NoClaimCredit'];
const idx = new Map(ids.map((p, j) => [p, j]));
const X = ids.map(() => Array(T).fill(null)), prem = ids.map(() => Array(T).fill(0));
for (const r of pol) {
  const j = idx.get(r.PolicyNum), t = YEARS.indexOf(+r.Year); if (t < 0 || !(w[j][t] > 0)) continue;
  X[j][t] = FEAT.map((k) => (k === '1' ? 1 : +r[k])); prem[j][t] = +r.Premium;
}
const pp = (j, t) => tot(loss[j][t]) / w[j][t]; // pure premium, $ per $M

// ---- Tweedie GLM, log link, prior weights w: IRLS for β given p; φ and p by profile likelihood
function solve(A, b) { const n = A.length, M = A.map((r, i) => [...r, b[i]]);
  for (let c = 0; c < n; c++) { let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]]; for (let r = 0; r < n; r++) if (r !== c) { const f = M[r][c] / M[c][c]; for (let k = c; k <= n; k++) M[r][k] -= f * M[c][k]; } }
  return M.map((r, i) => r[n] / r[i]); }
function irls(rows, p, cols) {
  const k = cols.length, xs = rows.map((r) => cols.map((c) => r.x[c]));
  let b = Array(k).fill(0); b[0] = Math.log(sum(rows.map((r) => r.w * r.y)) / sum(rows.map((r) => r.w)));
  for (let it = 0; it < 100; it++) {
    const A = zeros(k), g = Array(k).fill(0);
    rows.forEach((r, i) => { const eta = sum(xs[i].map((x, a) => x * b[a])), mu = Math.exp(eta), W = r.w * mu ** (2 - p), z = eta + (r.y - mu) / mu;
      for (let a = 0; a < k; a++) { g[a] += W * xs[i][a] * z; for (let c = 0; c < k; c++) A[a][c] += W * xs[i][a] * xs[i][c]; } });
    const nb = solve(A, g), d = Math.max(...nb.map((x, a) => Math.abs(x - b[a]))); b = nb; if (d < 1e-10) break;
  }
  return b;
}
function lgamma(x) { // Lanczos, x > 0
  const g = 7, c = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059,
    12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
  if (x < 0.5) return Math.log(Math.PI / Math.abs(Math.sin(Math.PI * x))) - lgamma(1 - x);
  x -= 1; let a = c[0]; const t = x + g + 0.5; for (let i = 1; i < 9; i++) a += c[i] / (x + i);
  return 0.5 * Math.log(2 * Math.PI) + (x + 0.5) * Math.log(t) - t + Math.log(a);
}
function tweedieLogLik(y, mu, phi, p) { // dispersion phi (already divided by the weight), 1 < p < 2
  const th = -(mu ** (2 - p)) / (phi * (2 - p)); if (y === 0) return th;
  const al = (2 - p) / (p - 1), lw = (j) => j * al * Math.log(y) - j * al * Math.log(p - 1) - j * (1 + al) * Math.log(phi) - j * Math.log(2 - p) - lgamma(j + 1) - lgamma(j * al);
  const jm = Math.max(1, Math.round(y ** (2 - p) / (phi * (2 - p)))), top = lw(jm); let s = 0;
  for (let j = jm; ; j++) { const v = lw(j) - top; s += Math.exp(v); if (v < -37) break; }
  for (let j = jm - 1; j >= 1; j--) { const v = lw(j) - top; s += Math.exp(v); if (v < -37) break; }
  return top + Math.log(s) - Math.log(y) + (y * mu ** (1 - p) / (1 - p) - mu ** (2 - p) / (2 - p)) / phi;
}
function fitGLM(rows, cols, P = null) {
  const prof = [];
  const at = (p) => {
    const b = irls(rows, p, cols), mu = rows.map((r) => Math.exp(sum(cols.map((c, a) => r.x[c] * b[a]))));
    const ll = (lphi) => sum(rows.map((r, i) => tweedieLogLik(r.y, mu[i], Math.exp(lphi) / r.w, p)));
    const pear = sum(rows.map((r, i) => r.w * (r.y - mu[i]) ** 2 / mu[i] ** p)) / (rows.length - cols.length);
    let lo = Math.log(pear) - 6, hi = Math.log(pear) + 3; const gr = (Math.sqrt(5) - 1) / 2; // golden section on log φ
    let x1 = hi - gr * (hi - lo), x2 = lo + gr * (hi - lo), f1 = ll(x1), f2 = ll(x2);
    for (let it = 0; it < 40; it++) { if (f1 > f2) { hi = x2; x2 = x1; f2 = f1; x1 = hi - gr * (hi - lo); f1 = ll(x1); } else { lo = x1; x1 = x2; f1 = f2; x2 = lo + gr * (hi - lo); f2 = ll(x2); } }
    return { p, b, phi: Math.exp((lo + hi) / 2), ll: Math.max(f1, f2) };
  };
  if (P === 1) return { p: 1, b: irls(rows, 1, cols) }; // quasi-Poisson: balance property Σ w x (y − μ) = 0
  if (P !== null) return at(P);
  for (let p = 1.1; p < 1.951; p += 0.1) prof.push(at(+p.toFixed(2)));
  let best = prof.reduce((a, c) => (c.ll > a.ll ? c : a)); // refine to 0.02 around the coarse optimum
  for (let p = best.p - 0.08; p <= best.p + 0.081; p += 0.02) { const q = +p.toFixed(2); if (q > 1.01 && q < 1.99 && !prof.some((r) => Math.abs(r.p - q) < 1e-9)) prof.push(at(q)); }
  best = prof.reduce((a, c) => (c.ll > a.ll ? c : a)); best.prof = prof.sort((a, c) => a.p - c.p); return best;
}
const ALL = FEAT.map((_, i) => i), NONCC = ALL.filter((i) => FEAT[i] !== 'NoClaimCredit');
const glmRows = (train) => { const r = []; ids.forEach((_, j) => train.forEach((t) => { if (X[j][t]) r.push({ x: X[j][t], y: pp(j, t), w: w[j][t] }); })); return r; };
const muOf = (g, cols, j, t) => (X[j][t] ? Math.exp(sum(cols.map((c, a) => X[j][t][c] * g.b[a]))) : NaN);

// ---- credibility on GLM relativities, with S93's mbs
function credOnGLM(train, mu, withClaims) { // mu[j][t]: GLM pure premium; returns predicted relativity per entity, per variant
  const v = ids.map((_, j) => train.map((t) => (w[j][t] > 0 ? w[j][t] * mu[j][t] : 0)));
  const rel = (src) => ids.map((_, j) => train.map((t, i) => (v[j][i] > 0 ? src[j][t].map((x) => x / v[j][i]) : Array(L).fill(0))));
  const out = {}, diag = {};
  const blend = (Xr, tag, S = null) => {
    const M = mbs(Xr, v, S);
    out[`${tag} matrix`] = M.pred.map(tot);
    const sp = Array(J).fill(0);
    for (let k = 0; k < L; k++) { const lam = M.Lam[k][k], s = M.S[k][k];
      M.mean.forEach((m, j) => { const z = M.wt[j] > 0 && lam > 0 ? lam / (lam + s / M.wt[j]) : 0; sp[j] += M.mu[k] + z * (m[k] - M.mu[k]); }); }
    out[`${tag} split`] = sp;
    const lam = q1(M.Lam), s = q1(M.S), mu0 = sum(M.mu);
    out[`${tag} unsplit`] = M.mean.map((m, j) => { const z = M.wt[j] > 0 && lam > 0 ? lam / (lam + s / M.wt[j]) : 0; return mu0 + z * (tot(m) - mu0); });
    out[`${tag} pool`] = M.mean.map(() => mu0);
    diag[tag] = { M, lamT: lam, sT: s };
  };
  blend(rel(loss), 'layer');
  blend(rel(lossB), 'band');
  if (withClaims) { // claims-based noise per unit of expected loss: ΣY_ℓY_m / Σṽ (compound-Poisson profile)
    const S = zeros(L), V = sum(v.map(sum));
    for (const [, t, y] of claims) if (train.includes(t)) for (let a = 0; a < L; a++) for (let b = 0; b < L; b++) S[a][b] += y[a] * y[b];
    blend(rel(loss), 'layer/claims', S.map((r) => r.map((x) => x / V)));
  }
  return { out, diag };
}

function foldPreds(train, h, report = false) {
  const g = fitGLM(glmRows(train), ALL), g0 = fitGLM(glmRows(train), NONCC), g1 = fitGLM(glmRows(train), ALL, 1);
  const mu = ids.map((_, j) => YEARS.map((_, t) => muOf(g, ALL, j, t))), mu0 = ids.map((_, j) => YEARS.map((_, t) => muOf(g0, NONCC, j, t)));
  const mu1 = ids.map((_, j) => YEARS.map((_, t) => muOf(g1, ALL, j, t)));
  const C = credOnGLM(train, mu, true), C0 = credOnGLM(train, mu0, false), C1 = credOnGLM(train, mu1, false), S93 = fits(train, Sclaims);
  const lossTr = sum(ids.map((_, j) => sum(train.map((t) => (w[j][t] > 0 ? tot(loss[j][t]) : 0)))));
  const premTr = sum(ids.map((_, j) => sum(train.map((t) => prem[j][t]))));
  const P = {};
  const put = (name, f) => { P[name] = ids.map((_, j) => f(j)); };
  if (h !== null) {
    put('pool', (j) => S93.pool[j]);
    put('fund premium', (j) => prem[j][h] / w[j][h] * lossTr / premTr);
    put('BS unsplit (no GLM)', (j) => S93['unsplit/years'][j]);
    put('BS split (no GLM)', (j) => S93['split/years'][j]);
    put('GLM', (j) => mu[j][h]);
    put('GLM rebalanced', (j) => mu[j][h] * C.out['layer pool'][j]);
    for (const v of ['unsplit', 'split', 'matrix']) put(`GLM × ${v}`, (j) => mu[j][h] * C.out[`layer ${v}`][j]);
    for (const v of ['unsplit', 'split', 'matrix']) put(`GLM × ${v}/claims`, (j) => mu[j][h] * C.out[`layer/claims ${v}`][j]);
    for (const v of ['split', 'matrix']) put(`GLM × band ${v}`, (j) => mu[j][h] * C.out[`band ${v}`][j]);
    put('GLM p=1 rebalanced', (j) => mu1[j][h] * C1.out['layer pool'][j]);
    put('GLM p=1 × unsplit', (j) => mu1[j][h] * C1.out['layer unsplit'][j]);
    put('GLM p=1 × split', (j) => mu1[j][h] * C1.out['layer split'][j]);
    put('GLM−ncc rebalanced', (j) => mu0[j][h] * C0.out['layer pool'][j]);
    put('GLM−ncc × unsplit', (j) => mu0[j][h] * C0.out['layer unsplit'][j]);
    put('GLM−ncc × split', (j) => mu0[j][h] * C0.out['layer split'][j]);
  }
  return { P, g, g0, g1, C, lossTr, premTr };
}

// Reused by lgpif-glm-shrink.js (S98): GLM fitting, relativity blends, Gini; the report below runs only as a script.
module.exports = { D, X, prem, pp, FEAT, ALL, NONCC, irls, fitGLM, glmRows, muOf, credOnGLM, gini, solve };
if (require.main !== module) return; // CommonJS: a top-level return ends the module when required

// ---- full-data fit: GLM and the relativities' moments
const ALLY = [0, 1, 2, 3, 4];
{
  const F = foldPreds(ALLY, null), g = F.g, f3 = (x) => x.toFixed(3);
  console.log(`S97. LGPIF ${J} entities, ${YEARS[0]}–${YEARS[T - 1]}; Tweedie GLM on pure premium ($ per $M coverage), weight = coverage`);
  console.log(`profile log-likelihood over p (all five years): ${g.prof.map((r) => `${r.p}: ${r.ll.toFixed(1)}`).join(', ')}`);
  console.log(`p̂ = ${g.p}, φ̂ = ${g.phi.toPrecision(3)}; coefficients (log scale):`);
  console.log('  ' + FEAT.map((k, a) => `${k === '1' ? 'intercept' : k} ${f3(g.b[a])}`).join(', '));
  console.log(`without no-claim credit: p̂ = ${F.g0.p}; LnCoverage ${f3(F.g0.b[NONCC.indexOf(FEAT.indexOf('LnCoverage'))])}`);
  console.log('quasi-Poisson (p = 1): ' + FEAT.map((k, a) => `${k === '1' ? 'intercept' : k} ${f3(F.g1.b[a])}`).join(', '));
  { // in-sample calibration by quintile of μ̂ (coverage-weighted), p̂ against p = 1
    const cal = (gg) => { const r = []; ids.forEach((_, j) => ALLY.forEach((t) => { if (X[j][t]) r.push({ v: w[j][t], y: pp(j, t), m: muOf(gg, ALL, j, t) }); }));
      r.sort((a, b) => a.m - b.m); const V = sum(r.map((x) => x.v)); let c = 0; const q = Array.from({ length: 5 }, () => ({ p: 0, y: 0 }));
      for (const x of r) { const b = Math.min(4, Math.floor(5 * (c + x.v / 2) / V)); c += x.v; q[b].p += x.v * x.m; q[b].y += x.v * x.y; }
      return q.map((x) => (x.p / x.y).toFixed(2)).join(' / '); };
    console.log(`in-sample pred/act by quintile of μ̂: p̂ ${cal(g)}; p = 1 ${cal(F.g1)}`);
  }
  const d = F.C.diag.layer, M = d.M, fm = (A) => A.map((r) => r.map((x) => x.toPrecision(3)).join(' ')).join(' | ');
  console.log(`GLM balance on all years: losses / Σ w·μ̂ = ${(F.lossTr / sum(M.wt)).toFixed(3)} (collective relativity per layer ${M.mu.map(f3).join(' / ')})`);
  console.log(`relativities by layer, per unit of expected loss: S (years) ${fm(M.S)}`);
  console.log(`  Λ̂ (PSD) ${fm(M.Lam)}   raw eigenvalues ${M.ev.map((x) => x.toPrecision(3)).join(' ')}`);
  console.log(`  unsplit: λ̂ = 1ᵀΛ̂1 = ${d.lamT.toPrecision(3)}, ŝ = 1ᵀŜ1 = ${d.sT.toPrecision(3)}, ṽ for z = ½: $${(d.sT / d.lamT / 1e3).toFixed(0)}k of expected loss over five years`);
  const order = [...M.wt.keys()].filter((j) => M.wt[j] > 0).sort((a, b) => M.wt[a] - M.wt[b]);
  for (const q of [0.5, 0.9, 0.99]) { const j = order[Math.floor(q * (order.length - 1))], zt = d.lamT / (d.lamT + d.sT / M.wt[j]);
    const zl = M.Lam.map((r, k) => (r[k] > 0 ? r[k] / (r[k] + M.S[k][k] / M.wt[j]) : 0));
    console.log(`  entity at ${Math.round(q * 100)}% of expected loss ($${(M.wt[j] / 1e3).toFixed(0)}k): z unsplit ${f3(zt)}, z per layer ${zl.map(f3).join(' / ')}`); }
  const B = F.C.diag.band.M;
  console.log(`  size bands: Λ̂ diag ${B.Lam.map((r, k) => r[k].toPrecision(3)).join(' / ')}; S diag ${B.S.map((r, k) => r[k].toPrecision(3)).join(' / ')}`);
}

// ---- held out: leave one year out
const recs = []; // {j, h, v, y, pred: {name: x}}
let names = null; const ps = [];
for (let h = 0; h < T; h++) {
  const train = ALLY.filter((t) => t !== h), F = foldPreds(train, h); names = names || Object.keys(F.P); ps.push(`${YEARS[h]}: ${F.g.p} (−ncc ${F.g0.p})`);
  ids.forEach((_, j) => { if (!(w[j][h] > 0) || !X[j][h] || !(sum(train.map((t) => w[j][t])) > 0)) return;
    recs.push({ j, h, v: w[j][h], y: pp(j, h), pred: Object.fromEntries(names.map((n) => [n, F.P[n][j]])) }); });
}
console.log(`\nheld out (leave one year out): ${recs.length} entity-years; Tweedie p̂ per fold ${ps.join(', ')}`);

const actual = sum(recs.map((r) => r.v * r.y));
function gini(rs, score, base) { // ordered Lorenz curve: sort by score/base, G_P = share of base premium, G_L = share of losses
  const a = rs.map((r) => ({ R: score(r) / base(r), P: base(r) * r.v, Lo: r.v * r.y })).sort((x, y) => x.R - y.R);
  const SP = sum(a.map((x) => x.P)), SL = sum(a.map((x) => x.Lo)); let gp = 0, gl = 0, area = 0;
  for (let i = 0; i < a.length;) { let dp = 0, dl = 0, k = i; while (k < a.length && a[k].R === a[i].R) { dp += a[k].P; dl += a[k].Lo; k++; } // ties as one step
    area += dp / SP * (gl + (gl + dl / SL)) / 2; gp += dp / SP; gl += dl / SL; i = k; }
  return 1 - 2 * area;
}
let seed = 20261130; const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const byEnt = new Map(); recs.forEach((r) => { if (!byEnt.has(r.j)) byEnt.set(r.j, []); byEnt.get(r.j).push(r); });
const ents = [...byEnt.keys()], NB = 200, boots = Array.from({ length: NB }, () => ents.flatMap(() => byEnt.get(ents[Math.floor(rnd() * ents.length)])));
const sd = (a) => { const m = sum(a) / a.length; return Math.sqrt(sum(a.map((x) => (x - m) ** 2)) / (a.length - 1)); };
const BASE = 'GLM rebalanced';
// Gini within each held-out year, then the mean over the five years (pooling the years would rank by the fold's level).
const perYear = (g) => (rs, n) => sum(YEARS.map((_, h) => g(rs.filter((r) => r.h === h), n))) / T;
const gCov = perYear((rs, n) => gini(rs, (r) => r.pred[n], () => 1)), gGLM = perYear((rs, n) => gini(rs, (r) => r.pred[n], (r) => r.pred[BASE]));
const gFund = perYear((rs, n) => gini(rs, (r) => r.pred[n], (r) => r.pred['fund premium']));
// Scores. MSE and MAE as asked; MAE is not consistent for the mean on zero-heavy data (its minimizer is the median,
// here 0), so also the Poisson deviance, a consistent score for the mean (Gneiting 2011) far less tail-driven than MSE.
const LOSS = { se: (p, y) => (p - y) ** 2, ae: (p, y) => Math.abs(p - y), pd: (p, y) => 2 * ((y > 0 ? y * Math.log(y / p) : 0) - (y - p)) };
const errF = (n, key, rs = recs) => sum(rs.map((r) => r.v * LOSS[key](r.pred[n], r.y)));
const pool = { se: errF('pool', 'se'), ae: errF('pool', 'ae'), pd: errF('pool', 'pd') };
const paired = (n, key) => { // entity-clustered paired difference to the base, % of pool
  const f = LOSS[key], d = new Map();
  recs.forEach((r) => d.set(r.j, (d.get(r.j) || 0) + r.v * (f(r.pred[n], r.y) - f(r.pred[BASE], r.y))));
  const a = ents.map((j) => d.get(j)); return [sum(a) / pool[key] * 100, Math.sqrt(a.length) * sd(a) / pool[key] * 100];
};
const bootG = (g, n) => sd(boots.map((b) => g(b, n))), bootD = (g, n) => sd(boots.map((b) => g(b, n) - g(b, BASE)));
console.log('\nerrors, coverage-weighted, pool = 100; Δ: paired difference to GLM rebalanced in % of pool ± entity-clustered SE');
console.log('method'.padEnd(22) + 'MSE'.padStart(7) + 'ΔMSE'.padStart(15) + 'MAE'.padStart(7) + 'ΔMAE'.padStart(15) + 'Pois dev'.padStart(9) + 'ΔPois dev'.padStart(15) + 'pred/act'.padStart(9));
for (const n of names) {
  const pm = (x) => `${x[0].toFixed(2)} ± ${x[1].toFixed(2)}`, col = (k) => (errF(n, k) / pool[k] * 100).toFixed(1).padStart(7) + (n === BASE ? '' : pm(paired(n, k))).padStart(15);
  console.log(n.padEnd(22) + col('se') + col('ae') + '  ' + col('pd') + (sum(recs.map((r) => r.v * r.pred[n])) / actual).toFixed(3).padStart(9));
}
console.log('MAE rewards predicting low: pool × c has MAE ' + [1, 0.75, 0.5, 0.25, 0].map((c) => `${c}: ${(sum(recs.map((r) => r.v * Math.abs(c * r.pred.pool - r.y))) / pool.ae * 100).toFixed(1)}`).join(', ') +
  '; Poisson deviance ' + [1, 0.75, 0.5].map((c) => `${c}: ${(sum(recs.map((r) => r.v * LOSS.pd(c * r.pred.pool, r.y))) / pool.pd * 100).toFixed(1)}`).join(', '));
console.log('\nGini ×100 within each held-out year, mean of the five (± entity bootstrap SE, 200 draws): base = coverage (segmentation),');
console.log('Δ to GLM rebalanced on that base, base = GLM rebalanced (lift over the GLM), base = fund premium (lift over the fund\'s rates)');
console.log('method'.padEnd(22) + 'Gini cov'.padStart(14) + 'Δ vs GLM'.padStart(14) + 'Gini|GLM'.padStart(14) + 'Gini|fund'.padStart(14));
for (const n of names) {
  const gc = gCov(recs, n), gg = gGLM(recs, n), gf = gFund(recs, n);
  console.log(n.padEnd(22) +
    `${(gc * 100).toFixed(1)} ± ${(bootG(gCov, n) * 100).toFixed(1)}`.padStart(14) +
    (n === BASE ? '' : `${((gc - gCov(recs, BASE)) * 100).toFixed(1)} ± ${(bootD(gCov, n) * 100).toFixed(1)}`).padStart(14) +
    (n === BASE ? '' : `${(gg * 100).toFixed(1)} ± ${(bootG(gGLM, n) * 100).toFixed(1)}`).padStart(14) +
    (n === 'fund premium' ? '' : `${(gf * 100).toFixed(1)} ± ${(bootG(gFund, n) * 100).toFixed(1)}`).padStart(14));
}
// Predicted vs actual by quintile of each method's own prediction (coverage-weighted bins): auto-calibration check.
console.log('\npredicted / actual by quintile of the method\'s prediction (coverage-weighted; Q1 = lowest), and the bins\' share of losses:');
for (const n of ['pool', 'fund premium', 'GLM', 'GLM rebalanced', 'GLM × unsplit', 'GLM × split', 'GLM × band split', 'GLM p=1 rebalanced', 'GLM p=1 × split', 'BS split (no GLM)']) {
  const a = [...recs].sort((x, y) => x.pred[n] - y.pred[n]), V = sum(a.map((r) => r.v)); let c = 0; const q = Array.from({ length: 5 }, () => ({ p: 0, y: 0 }));
  for (const r of a) { const b = Math.min(4, Math.floor(5 * (c + r.v / 2) / V)); c += r.v; q[b].p += r.v * r.pred[n]; q[b].y += r.v * r.y; }
  console.log('  ' + n.padEnd(20) + q.map((x) => (x.y > 0 ? (x.p / x.y).toFixed(2) : '∞')).join(' / ').padEnd(34) + '  loss share ' + q.map((x) => (x.y / actual * 100).toFixed(0) + '%').join(' / '));
}
// Per held-out year: MSE and MAE of the main methods relative to pool.
console.log('\nper held-out year, MSE / Poisson deviance relative to pool = 100:');
const mainN = ['fund premium', 'GLM rebalanced', 'GLM × unsplit', 'GLM × split', 'GLM × matrix', 'GLM p=1 × split', 'BS split (no GLM)'];
console.log('year  ' + mainN.map((n) => n.padStart(20)).join(''));
for (let h = 0; h < T; h++) {
  const rs = recs.filter((r) => r.h === h), e = (n, k) => errF(n, k, rs) / errF('pool', k, rs) * 100;
  console.log(`${YEARS[h]}  ` + mainN.map((n) => `${e(n, 'se').toFixed(1)} / ${e(n, 'pd').toFixed(1)}`.padStart(20)).join(''));
}
