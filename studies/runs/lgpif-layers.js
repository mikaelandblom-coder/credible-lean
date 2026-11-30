// Real data, claim-size layers (Finding 52): Wisconsin Local Government Property Insurance Fund (Frees, Loss
// Data Analytics, open textbook). PropertyFundInsample.csv: entity-years 2006–2010 with building-and-contents
// coverage BCcov (the volume); CLAIMLEVEL.csv: the individual claims. Downloaded at run time into
// studies/data/lgpif/ (gitignored; no license file in the source repo). Cohorts = entities (experience rating of
// single risks, the setting of primary/excess split plans). Layers GIVEN (not fitted): [0, 25k), [25k, 250k),
// [250k, ∞). Pure premium = losses per $M of coverage.
// Fits of the total next-year pure premium, all from the same moment estimates (multidimensional
// Bühlmann–Straub, B&G 2005 ch. 7; Ŝ within, Λ̂ between, projected to PSD; collective = coverage-weighted mean):
//   pool, own, unsplit (one z on the total: P = 1 with 1ᵀŜ1, 1ᵀΛ̂1), split (one z per layer), matrix (Z*),
//   freq×sev (BS on claim frequency, BS on mean severity weighted by claim counts, product), fs+corr (plus the
//   product's bias (1 − zF zY)L̂_FY), fs+bal (rescaled to the training years' losses); size bands (Finding 53):
//   band split (each band's pure premium on its own), band f×s (per band frequency × mean size, rescaled).
// Noise Ŝ two ways: 'years' (within-entity residuals, B&G) and 'claims' (ΣY_ℓY_m/Σw, compound-Poisson profile).
// Held out: leave one year out (fit the other four, predict it), coverage-weighted. Run: node studies/runs/lgpif-layers.js
'use strict';
const fs = require('fs'), path = require('path'), { execFileSync } = require('child_process');
const DIR = path.join(__dirname, '../data/lgpif');
const SRC = 'https://raw.githubusercontent.com/OpenActTexts/Loss-Data-Analytics/master/Data/';
function get(name) {
  const f = path.join(DIR, name);
  if (!fs.existsSync(f)) { fs.mkdirSync(DIR, { recursive: true }); execFileSync('curl', ['-sSfL', '-m', '60', '-o', f, SRC + name]); }
  const [h, ...rows] = fs.readFileSync(f, 'utf8').trim().split(/\r?\n/).map((l) => l.split(','));
  return rows.map((r) => Object.fromEntries(h.map((k, i) => [k, r[i]])));
}
const pol = get('PropertyFundInsample.csv'), clm = get('CLAIMLEVEL.csv');
const YEARS = [2006, 2007, 2008, 2009, 2010], T = YEARS.length;
const CUTS = [25e3, 250e3], L = CUTS.length + 1; // given layer bounds
const layerSplit = (y) => { const b = [0, ...CUTS, Infinity]; return b.slice(0, -1).map((lo, k) => Math.max(0, Math.min(y, b[k + 1]) - lo)); };
const sum = (a) => a.reduce((s, x) => s + x, 0);

// ---- assemble entity × year × layer
const ids = [...new Set(pol.map((r) => r.PolicyNum))], J = ids.length, idx = new Map(ids.map((p, j) => [p, j]));
const w = ids.map(() => Array(T).fill(0)), loss = ids.map(() => YEARS.map(() => Array(L).fill(0)));
const cnt = ids.map(() => Array(T).fill(0)), sevSum = ids.map(() => Array(T).fill(0));
// size bands (Finding 53): claims by size, [0, 25k), [25k, 250k), [250k, ∞); count and loss per band
const bandOf = (y) => CUTS.filter((c) => y >= c).length;
const cntB = ids.map(() => YEARS.map(() => Array(L).fill(0))), lossB = ids.map(() => YEARS.map(() => Array(L).fill(0)));
for (const r of pol) { const j = idx.get(r.PolicyNum), t = YEARS.indexOf(+r.Year); if (t >= 0) w[j][t] = +r.BCcov / 1e6; }
const claims = []; // for the claims-based S: [j, t, layer vector]
let unmatched = 0;
for (const c of clm) {
  const j = idx.get(c.PolicyNum), t = YEARS.indexOf(+c.Year), y = +c.Claim;
  if (j === undefined || t < 0 || !(w[j][t] > 0) || !(y > 0)) { unmatched++; continue; }
  const v = layerSplit(y);
  v.forEach((x, k) => { loss[j][t][k] += x; });
  cnt[j][t]++; sevSum[j][t] += y; claims.push([j, t, v]);
  { const b = bandOf(y); cntB[j][t][b]++; lossB[j][t][b] += y; }
}

// ---- small linear algebra
const zeros = (n, m = n) => Array.from({ length: n }, () => Array(m).fill(0));
const eye = (n) => zeros(n).map((r, i) => r.map((_, k) => (i === k ? 1 : 0)));
const add = (A, B, s = 1) => A.map((r, i) => r.map((x, k) => x + s * B[i][k]));
const scale = (A, s) => A.map((r) => r.map((x) => x * s));
const mul = (A, B) => A.map((r) => B[0].map((_, k) => sum(r.map((x, i) => x * B[i][k]))));
const mv = (A, v) => A.map((r) => sum(r.map((x, i) => x * v[i])));
function inv(A) { // Gauss–Jordan, small n
  const n = A.length, M = A.map((r, i) => [...r, ...eye(n)[i]]);
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    [M[c], M[p]] = [M[p], M[c]]; const d = M[c][c]; if (Math.abs(d) < 1e-300) throw new Error('singular');
    for (let k = 0; k < 2 * n; k++) M[c][k] /= d;
    for (let r = 0; r < n; r++) if (r !== c) { const f = M[r][c]; for (let k = 0; k < 2 * n; k++) M[r][k] -= f * M[c][k]; }
  }
  return M.map((r) => r.slice(n));
}
function psd(A) { // symmetric Jacobi eigen-decomposition, clip negative eigenvalues at 0
  const n = A.length; let M = A.map((r) => r.slice()), V = eye(n);
  for (let sweep = 0; sweep < 60; sweep++) for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
    if (Math.abs(M[p][q]) < 1e-30) continue;
    const th = (M[q][q] - M[p][p]) / (2 * M[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1));
    const c = 1 / Math.sqrt(t * t + 1), s = t * c, G = eye(n); G[p][p] = c; G[q][q] = c; G[p][q] = s; G[q][p] = -s;
    M = mul(mul(G.map((r, i) => r.map((_, k) => G[k][i])), M), G); V = mul(V, G);
  }
  const ev = M.map((r, i) => Math.max(r[i], 0));
  return { P: V.map((r, i) => V.map((_, k) => sum(ev.map((e, m) => r[m] * e * V[k][m])))), ev: M.map((r, i) => r[i]) };
}

// ---- multidimensional Bühlmann–Straub on cohorts with vector data X[j][t] (P components), volumes v[j][t]
// Snoise: given P×P noise per unit volume, or null for the within-cohort estimate (pooled by degrees of freedom).
function mbs(X, v, Snoise) {
  const P = X[0][0].length, Jn = X.length;
  const wt = v.map((r) => sum(r)), act = wt.map((x) => x > 0);
  const mean = X.map((r, j) => (act[j] ? r[0].map((_, k) => sum(r.map((x, t) => v[j][t] * x[k])) / wt[j]) : Array(P).fill(0)));
  let S = Snoise;
  if (!S) {
    S = zeros(P); let df = 0;
    X.forEach((r, j) => { const n = v[j].filter((x) => x > 0).length; if (n < 2) return; df += n - 1;
      r.forEach((x, t) => { if (!(v[j][t] > 0)) return; const d = x.map((y, k) => y - mean[j][k]);
        for (let a = 0; a < P; a++) for (let b = 0; b < P; b++) S[a][b] += v[j][t] * d[a] * d[b]; }); });
    S = scale(S, 1 / df);
  }
  const W = sum(wt), Ja = act.filter(Boolean).length, xw = Array(P).fill(0);
  mean.forEach((m, j) => m.forEach((x, k) => { xw[k] += wt[j] * x / W; }));
  let B = zeros(P);
  mean.forEach((m, j) => { if (!act[j]) return; const d = m.map((x, k) => x - xw[k]);
    for (let a = 0; a < P; a++) for (let b = 0; b < P; b++) B[a][b] += wt[j] / W * d[a] * d[b]; });
  const c = (Ja - 1) / Ja / sum(wt.map((x) => x / W * (1 - x / W)));
  const LamRaw = scale(add(scale(B, Ja / (Ja - 1)), scale(S, Ja / W), -1), c);
  const { P: Lam, ev } = psd(LamRaw);
  const Z = wt.map((x) => (x > 0 ? mul(Lam, inv(add(Lam, scale(S, 1 / x)))) : zeros(P)));
  const Zs = Z.reduce((A, B2) => add(A, B2), zeros(P));
  // Collective: the coverage-weighted mean (unbiased). B&G's credibility-weighted (ΣZ)⁻¹ΣZⱼX̄ⱼ is ill-conditioned
  // here (Λ̂ near singular: no detectable heterogeneity in the upper layers) and gave a top-layer collective 30× too high.
  void Zs; const mu = xw;
  const pred = mean.map((m, j) => mu.map((x, k) => x + mv(Z[j], m.map((y, i) => y - mu[i]))[k]));
  return { pred, Z, S, Lam, LamRaw, ev, mu, wt, mean };
}
const tot = (v) => sum(v);
const ones = Array(L).fill(1);
const q1 = (A) => sum(mv(A, ones)); // 1ᵀA1

function fits(train, Sclaims) {
  // train: list of year indices used
  const Xl = ids.map((_, j) => train.map((t) => (w[j][t] > 0 ? loss[j][t].map((x) => x / w[j][t]) : Array(L).fill(0))));
  const v = ids.map((_, j) => train.map((t) => w[j][t]));
  const out = {};
  for (const mode of ['years', 'claims']) {
    const Sg = mode === 'claims' ? Sclaims(train) : null;
    const M = mbs(Xl, v, Sg); // matrix
    out[`matrix/${mode}`] = M.pred.map(tot);
    // split: each layer its own scalar BS with the same S_ll and Λ_ll (diagonal of the same estimates)
    const sp = Array(J).fill(0);
    for (let k = 0; k < L; k++) {
      const lam = M.Lam[k][k], s = M.S[k][k];
      const z = M.wt.map((x) => (x > 0 && lam > 0 ? lam / (lam + s / x) : 0)), zs = sum(z);
      const mean = Xl.map((r, j) => (M.wt[j] > 0 ? sum(r.map((x, t) => v[j][t] * x[k])) / M.wt[j] : 0));
      void zs; const mu = sum(mean.map((x, j) => M.wt[j] * x)) / sum(M.wt);
      mean.forEach((x, j) => { sp[j] += mu + z[j] * (x - mu); });
    }
    out[`split/${mode}`] = sp;
    // unsplit: P = 1 on the total with 1ᵀS1, 1ᵀΛ1 (= BS on the totals, before truncation)
    const lam = q1(M.Lam), s = q1(M.S);
    const z = M.wt.map((x) => (x > 0 && lam > 0 ? lam / (lam + s / x) : 0)), zs = sum(z);
    const mean = M.pred.map((_, j) => (M.wt[j] > 0 ? sum(Xl[j].map((x, t) => v[j][t] * tot(x))) / M.wt[j] : 0));
    void zs; const mu = sum(mean.map((x, j) => M.wt[j] * x)) / sum(M.wt);
    out[`unsplit/${mode}`] = mean.map((x, j) => mu + z[j] * (x - mu));
    if (mode === 'years') {
      out.own = mean; out.pool = mean.map(() => sum(mean.map((x, j) => M.wt[j] * x)) / sum(M.wt));
      out._diag = { Z: M.Z, wt: M.wt, Lam: M.Lam, S: M.S, ev: M.ev, mu: M.mu };
    } else out._diagC = { S: M.S, Lam: M.Lam };
  }
  // frequency × severity: BS on frequency (per $M), BS on mean severity weighted by counts; product
  const F = mbs(ids.map((_, j) => train.map((t) => [w[j][t] > 0 ? cnt[j][t] / w[j][t] : 0])), ids.map((_, j) => train.map((t) => w[j][t])), null);
  const Sv = mbs(ids.map((_, j) => train.map((t) => [cnt[j][t] > 0 ? sevSum[j][t] / cnt[j][t] : 0])), ids.map((_, j) => train.map((t) => cnt[j][t])), null);
  out['freq×sev'] = ids.map((_, j) => F.pred[j][0] * (Sv.wt[j] > 0 ? Sv.pred[j][0] : Sv.mu[0]));
  // Bias of the product (collective known; count and mean size uncorrelated within an entity, sizes independent of
  // counts): E[φ̂ψ̂] − E[μFμY] = −(1 − zF·zY)·L_FY. Correction: add (1 − zF zY)·L̂_FY, with L̂_FY the coverage-weighted
  // cross-product of entity means over entities with claims (no noise cross term to subtract, by the same assumption).
  const zF = F.Z.map((Zj) => Zj[0][0]), zY = Sv.Z.map((Zj) => Zj[0][0]), fbar = F.mu[0], ybar = Sv.mu[0];
  let lnum = 0, lden = 0;
  ids.forEach((_, j) => { if (!(Sv.wt[j] > 0)) return; lnum += F.wt[j] * (F.mean[j][0] - fbar) * (Sv.mean[j][0] - ybar); lden += F.wt[j]; });
  const LFY = lnum / lden;
  out['fs+corr'] = out['freq×sev'].map((x, j) => x + (1 - zF[j] * zY[j]) * LFY);
  // Off-balance: rescale to the training years' total losses (the actuary's usual fix).
  const lossTrain = sum(ids.map((_, j) => sum(train.map((t) => tot(loss[j][t]))))), predTrain = sum(ids.map((_, j) => F.wt[j] * out['freq×sev'][j]));
  out['fs+bal'] = out['freq×sev'].map((x) => x * lossTrain / predTrain);
  // Size bands. 'band split': each band's pure premium (loss of claims in the band per $M) blended on its own
  // (linear; optimal under equidispersion and uncorrelated band levels, bestZ_bands_of_equidispersed).
  // 'band f×s': per band, BS frequency × BS mean size (volume: the band's claim count), summed, rescaled to balance.
  const vT = ids.map((_, j) => train.map((t) => w[j][t]));
  const XB = ids.map((_, j) => train.map((t) => (w[j][t] > 0 ? lossB[j][t].map((x) => x / w[j][t]) : Array(L).fill(0))));
  const MB = mbs(XB, vT, null);
  const bs = Array(J).fill(0), bfs = Array(J).fill(0);
  for (let k = 0; k < L; k++) {
    const lam = MB.Lam[k][k], sk = MB.S[k][k], muk = MB.mu[k];
    MB.mean.forEach((m, j) => { const z = MB.wt[j] > 0 && lam > 0 ? lam / (lam + sk / MB.wt[j]) : 0; bs[j] += muk + z * (m[k] - muk); });
    const Fk = mbs(ids.map((_, j) => train.map((t) => [w[j][t] > 0 ? cntB[j][t][k] / w[j][t] : 0])), vT, null);
    const Sk = mbs(ids.map((_, j) => train.map((t) => [cntB[j][t][k] > 0 ? lossB[j][t][k] / cntB[j][t][k] : 0])),
      ids.map((_, j) => train.map((t) => cntB[j][t][k])), null);
    ids.forEach((_, j) => { bfs[j] += Fk.pred[j][0] * (Sk.wt[j] > 0 ? Sk.pred[j][0] : Sk.mu[0]); });
  }
  out['band split'] = bs;
  const pB = sum(ids.map((_, j) => F.wt[j] * bfs[j]));
  out['band f×s'] = bfs.map((x) => x * lossTrain / pB);
  out._band = { S: MB.S, Lam: MB.Lam, scale: lossTrain / pB };
  out._fs = { LFY, fbar, ybar, scale: lossTrain / predTrain };
  return out;
}
const Sclaims = (train) => {
  const S = zeros(L), W = sum(ids.map((_, j) => sum(train.map((t) => w[j][t]))));
  for (const [, t, v] of claims) if (train.includes(t)) for (let a = 0; a < L; a++) for (let b = 0; b < L; b++) S[a][b] += v[a] * v[b];
  return scale(S, 1 / W);
};

// Reused by lgpif-glm.js (S97): data, layer/band arrays and the moment code; the report below runs only as a script.
module.exports = { pol, clm, ids, J, w, loss, lossB, cnt, cntB, claims, YEARS, T, CUTS, L, sum, zeros, eye, add, scale, mul, mv, inv, psd, mbs, q1, fits, Sclaims };
if (require.main !== module) return; // CommonJS: a top-level return ends the module when required

// ---- describe
const allY = claims.map((c) => tot(c[2]));
console.log(`LGPIF: ${J} entities, years ${YEARS[0]}–${YEARS[T - 1]}, ${claims.length} claims matched (${unmatched} not), layers [0, 25k), [25k, 250k), [250k, ∞) (given)`);
console.log(`claims per layer: ${[0, 1, 2].map((k) => claims.filter((c) => c[2][k] > 0).length).join(' / ')}; losses per layer ($M): ${[0, 1, 2].map((k) => (sum(claims.map((c) => c[2][k])) / 1e6).toFixed(1)).join(' / ')}; largest claim $${(Math.max(...allY) / 1e6).toFixed(1)}M`);
const covT = ids.map((_, j) => sum(w[j]));
const qs = (a, d = 2) => { const s = [...a].sort((x, y) => x - y); return [0, 0.1, 0.5, 0.9, 1].map((p) => s[Math.min(s.length - 1, Math.floor(p * s.length))].toFixed(d)).join(' / '); };
console.log(`coverage per entity, 5 years ($M) min/10%/median/90%/max: ${qs(covT, 1)}`);

// ---- full-data fit: the estimated moments and Z
{
  const f = fits([0, 1, 2, 3, 4], Sclaims), d = f._diag, dc = f._diagC;
  const fm = (A, s = 1) => A.map((r) => r.map((x) => (x * s).toPrecision(3)).join(' ')).join(' | ');
  console.log('\nall five years, pure premium in $ per $M coverage:');
  {
    // Equidispersion check (Finding 53): within-entity year-to-year covariance of band claim counts per $M
    // (B&G within estimator, volume = coverage) against the Poisson value diag(f̄_b).
    const all = [0, 1, 2, 3, 4], vA = ids.map((_, j) => all.map((t) => w[j][t]));
    const C = mbs(ids.map((_, j) => all.map((t) => (w[j][t] > 0 ? cntB[j][t].map((x) => x / w[j][t]) : Array(L).fill(0)))), vA, null);
    const corr = (A, a, b) => A[a][b] / Math.sqrt(A[a][a] * A[b][b]);
    console.log(`band counts: within S (per $M) diag ${C.S.map((r, i) => r[i].toPrecision(3)).join(' / ')} against Poisson f̄_b ${C.mu.map((x) => x.toPrecision(3)).join(' / ')}` +
      ` (dispersion ${C.S.map((r, i) => (r[i] / C.mu[i]).toFixed(2)).join(' / ')}); noise corr 12 ${corr(C.S, 0, 1).toFixed(3)}, 13 ${corr(C.S, 0, 2).toFixed(3)}, 23 ${corr(C.S, 1, 2).toFixed(3)}`);
    const B = f._band;
    console.log(`band pure premiums: noise corr 12 ${corr(B.S, 0, 1).toFixed(3)}, 13 ${corr(B.S, 0, 2).toFixed(3)}, 23 ${corr(B.S, 1, 2).toFixed(3)}; Λ̂ diag ${B.Lam.map((r, i) => r[i].toPrecision(3)).join(' / ')}`);
  }
  console.log(`freq×sev: f̄ = ${f._fs.fbar.toFixed(4)} claims per $M, ȳ = $${f._fs.ybar.toFixed(0)}, L̂_FY = ${f._fs.LFY.toFixed(1)} (${(f._fs.LFY / (f._fs.fbar * f._fs.ybar) * 100).toFixed(1)}% of f̄ȳ), balance factor ${f._fs.scale.toFixed(3)}`);
  console.log(`collective mu (matrix, years) per layer: ${d.mu.map((x) => x.toFixed(0)).join(' / ')}`);
  console.log(`S  (years, per $M of volume):  ${fm(d.S)}`);
  console.log(`S  (claims):                   ${fm(dc.S)}`);
  console.log(`Lam (years, PSD):              ${fm(d.Lam)}   raw eigenvalues ${d.ev.map((x) => x.toPrecision(3)).join(' ')}`);
  console.log(`Lam (claims, PSD):             ${fm(dc.Lam)}`);
  const order = [...d.wt.keys()].filter((j) => d.wt[j] > 0).sort((a, b) => d.wt[a] - d.wt[b]);
  for (const p of [0.1, 0.5, 0.9, 0.99]) {
    const j = order[Math.floor(p * (order.length - 1))];
    console.log(`  entity at ${Math.round(p * 100)}% of coverage ($${d.wt[j].toFixed(0)}M): Z = ${fm(d.Z[j])}`);
  }
}

// ---- held out: leave one year out
const names = ['pool', 'own', 'unsplit/years', 'split/years', 'matrix/years', 'unsplit/claims', 'split/claims', 'matrix/claims', 'freq×sev', 'fs+corr', 'fs+bal', 'band split', 'band f×s'];
const acc = Object.fromEntries(names.map((n) => [n, { se: 0, ae: 0, pred: 0 }]));
const perEnt = ids.map(() => Object.fromEntries(names.map((n) => [n, { se: 0, ae: 0 }]))); // for clustered SEs
let wsum = 0, actual = 0;
const perFold = [];
for (let h = 0; h < T; h++) {
  const train = [0, 1, 2, 3, 4].filter((t) => t !== h), f = fits(train, Sclaims), row = {};
  let fw = 0; const se = Object.fromEntries(names.map((n) => [n, 0]));
  ids.forEach((_, j) => { const v = w[j][h]; if (!(v > 0) || !(sum(train.map((t) => w[j][t])) > 0)) return;
    const y = tot(loss[j][h]) / v; fw += v; wsum += v; actual += v * y;
    for (const n of names) { const e = f[n][j] - y; se[n] += v * e * e; acc[n].se += v * e * e; acc[n].ae += v * Math.abs(e); acc[n].pred += v * f[n][j];
      perEnt[j][n].se += v * e * e; perEnt[j][n].ae += v * Math.abs(e); } });
  for (const n of names) row[n] = se[n] / se.pool * 100; perFold.push([YEARS[h], row]);
}
console.log('\nheld out (leave one year out), coverage-weighted; MSE relative to pool = 100 per held-out year:');
console.log('year   ' + names.map((n) => n.padStart(15)).join(''));
for (const [y, r] of perFold) console.log(`${y}   ` + names.map((n) => r[n].toFixed(1).padStart(15)).join(''));
console.log('all    ' + names.map((n) => (acc[n].se / acc.pool.se * 100).toFixed(1).padStart(15)).join(''));
console.log('MAE    ' + names.map((n) => (acc[n].ae / acc.pool.ae * 100).toFixed(1).padStart(15)).join(''));
console.log('pred/act ' + names.map((n) => (acc[n].pred / actual).toFixed(3).padStart(15)).join('').slice(2));
// Paired differences against unsplit (same moments), clustered by entity: difference in % of pool, ± 1 SE.
const se1 = (n, base, key) => {
  const d = perEnt.map((r) => r[n][key] - r[base][key]), m = sum(d) / J;
  const sd = Math.sqrt(sum(d.map((x) => (x - m) * (x - m))) / (J - 1));
  return [sum(d) / acc.pool[key] * 100, Math.sqrt(J) * sd / acc.pool[key] * 100];
};
for (const key of ['se', 'ae']) {
  console.log(`\n${key === 'se' ? 'MSE' : 'MAE'} difference to unsplit (same S), % of pool, ± entity-clustered SE:`);
  for (const mode of ['years', 'claims']) for (const n of [`split/${mode}`, `matrix/${mode}`]) {
    const [d, e] = se1(n, `unsplit/${mode}`, key); console.log(`  ${n.padEnd(15)} ${d.toFixed(2).padStart(7)} ± ${e.toFixed(2)}`); }
  for (const n of ['freq×sev', 'fs+corr', 'fs+bal', 'band split', 'band f×s']) { const [d, e] = se1(n, 'unsplit/years', key); console.log(`  ${n.padEnd(15)} ${d.toFixed(2).padStart(7)} ± ${e.toFixed(2)}  (vs unsplit/years)`); }
}

