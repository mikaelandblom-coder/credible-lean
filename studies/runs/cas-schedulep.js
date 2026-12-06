// S126. Real data: CAS Schedule P, other liability. Cohort = company, year = accident year 1988-1997, response = incurred
// loss ratio at development lag 10 (net of reinsurance), volume = net earned premium ($M). studies/data/cas-othliab.csv
// (built by cas-schedulep-data.py). A cell is used only if its premium is at least $0.1M and its incurred loss is not
// negative (the file has negative and near-zero premiums; one cell of premium $10k has ratio 241 and doubles the pooled σ²);
// a company needs >= MINY valid training years and a valid target cell.
// Questions: (1) the z distribution; (2) is the between-company correlation real, and does it shrink with volume
// (thesis eq. (16): cov = ρσ²/√(wᵢwⱼ), flat correlation) or stay flat in covariance (Finding 23: shock c, correlation rising
// with volume)? (3) held-out year: independent BS, corrBS (ρ̂, ρ = 0), the thesis σσρ table, and the shock form.
// Run: node studies/runs/cas-schedulep.js [othliab|wkcomp|comauto]   (S127: the other two lines, same layout)
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const LOB = process.argv[2] || 'othliab';
const LOBNAME = { othliab: 'other liability', wkcomp: "workers' compensation", comauto: 'commercial auto' }[LOB];
const FLOOR = 0.1, MINY = 4, B = 300, T0 = 1988;
const rows = fs.readFileSync(path.join(__dirname, '../data/cas-' + LOB + '.csv'), 'utf8').split('\n')
  .filter((l) => l && !l.startsWith('#') && !l.startsWith('GR')).map((l) => l.split(',').map(Number));
const cos = [...new Set(rows.map((r) => r[0]))], TT = 10;
const XF = cos.map(() => Array(TT).fill(0)), WF = cos.map(() => Array(TT).fill(0));
for (const [g, ay, pr, inc] of rows) {
  const j = cos.indexOf(g);
  if (pr / 1000 >= FLOOR && inc >= 0) { WF[j][ay - T0] = pr / 1000; XF[j][ay - T0] = inc / pr; }
}
const q = (a, p) => { const s = [...a].sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const qs = (a, d = 2) => [0, 0.1, 0.25, 0.5, 0.75, 0.9, 1].map((p) => q(a, p).toFixed(d)).join(' / ');
// the training set for target year k (years 0..k-1; companies with >= MINY valid years and a valid target cell)
function fold(k) {
  const ids = cos.map((_, j) => j).filter((j) => WF[j].slice(0, k).filter((x) => x > 0).length >= MINY && (k >= TT || WF[j][k] > 0));
  return { ids, d: { X: ids.map((j) => XF[j].slice(0, k)), w: ids.map((j) => WF[j].slice(0, k)) } };
}

// ---------------------------------------------------------------- the pair model
// r = X − m (own weighted mean); for i ≠ j and a year t both observed, with aᵢₜ = wᵢₜ/wᵢ*:
//   shock (Finding 23): cov(eᵢₛ, eⱼₛ) = c           → E rᵢₜ rⱼₜ = c · x1,  x1 = 1 − aᵢₜ − aⱼₜ + Σₛ aᵢₛ aⱼₛ
//   eq. (16):           cov(eᵢₛ, eⱼₛ) = h/√(wᵢₛwⱼₛ) → E rᵢₜ rⱼₜ = h · x2,  x2 = (1 − aᵢₜ − aⱼₜ)/√(wᵢₜwⱼₜ) + Σₛ aᵢₛ aⱼₛ/√(wᵢₛwⱼₛ)
// (years independent, so the cross-year terms vanish; both exact, the first-order bias of centering on the own mean is in x1, x2).
// The diagonal: var rᵢₜ = (1 − 2aᵢₜ)(c + s²/wᵢₜ) + c Σₛ aᵢₛ² + s²/wᵢ*.
function pairModel(d, orig) {
  const J = d.X.length, T = d.X[0].length, wt = d.w.map(sum);
  const a = d.w.map((r, j) => r.map((x) => x / wt[j]));
  const m = d.X.map((r, j) => sum(r.map((x, t) => d.w[j][t] * x)) / wt[j]);
  const r = d.X.map((row, j) => row.map((x, t) => (d.w[j][t] > 0 ? x - m[j] : 0)));
  const sa2 = a.map((row) => sum(row.map((x) => x * x)));
  const P = { J, T, wt, a, m, r, sa2, q: [], x1: [], x2: [], i: [], j: [], t: [], wi: [], wj: [] };
  for (let i = 0; i < J; i++) for (let j = i + 1; j < J; j++) {
    if (orig && orig[i] === orig[j]) continue;
    let s1 = 0, s2 = 0;
    for (let t = 0; t < T; t++) if (d.w[i][t] > 0 && d.w[j][t] > 0) { const p = a[i][t] * a[j][t]; s1 += p; s2 += p / Math.sqrt(d.w[i][t] * d.w[j][t]); }
    for (let t = 0; t < T; t++) if (d.w[i][t] > 0 && d.w[j][t] > 0) {
      const wi = d.w[i][t], wj = d.w[j][t], u = 1 - a[i][t] - a[j][t];
      P.q.push(r[i][t] * r[j][t]); P.x1.push(u + s1); P.x2.push(u / Math.sqrt(wi * wj) + s2);
      P.i.push(i); P.j.push(j); P.t.push(t); P.wi.push(wi); P.wj.push(wj);
    }
  }
  return P;
}
// (ĉ, ŝ²) by a few reweighted passes (weights 1/(VᵢVⱼ) for pairs, 1/V² for the diagonal; V = c + s²/w), truncated at 0
function shockParams(P, d, s2init) {
  let c = 0, s2 = s2init;
  for (let it = 0; it < 4; it++) {
    const V = (j, t) => c + s2 / d.w[j][t];
    let num = 0, den = 0;
    for (let n = 0; n < P.q.length; n++) { const om = 1 / (V(P.i[n], P.t[n]) * V(P.j[n], P.t[n])); num += om * P.q[n] * P.x1[n]; den += om * P.x1[n] * P.x1[n]; }
    c = Math.max(0, num / den);
    let n2 = 0, d2 = 0;
    for (let j = 0; j < P.J; j++) for (let t = 0; t < P.T; t++) if (d.w[j][t] > 0) {
      const om = 1 / V(j, t) ** 2, g = 1 - 2 * P.a[j][t] + P.sa2[j], dd = (1 - 2 * P.a[j][t]) / d.w[j][t] + 1 / P.wt[j];
      n2 += om * dd * (P.r[j][t] ** 2 - c * g); d2 += om * dd * dd;
    }
    s2 = Math.max(0, n2 / d2);
  }
  return { c, s2 };
}
// the two-coefficient regression E q = c x1 + h x2 (weights 1/(VᵢVⱼ) at the shock fit's V); returns the weighted R² of each model
function pairRegress(P, d, par) {
  const V = (j, t) => par.c + par.s2 / d.w[j][t];
  const S = { 11: 0, 12: 0, 22: 0, q1: 0, q2: 0, qq: 0 };
  for (let n = 0; n < P.q.length; n++) {
    const om = 1 / (V(P.i[n], P.t[n]) * V(P.j[n], P.t[n]));
    S[11] += om * P.x1[n] ** 2; S[12] += om * P.x1[n] * P.x2[n]; S[22] += om * P.x2[n] ** 2;
    S.q1 += om * P.q[n] * P.x1[n]; S.q2 += om * P.q[n] * P.x2[n]; S.qq += om * P.q[n] ** 2;
  }
  const det = S[11] * S[22] - S[12] ** 2;
  const c2 = (S.q1 * S[22] - S.q2 * S[12]) / det, h2 = (S.q2 * S[11] - S.q1 * S[12]) / det;
  const cOnly = S.q1 / S[11], hOnly = S.q2 / S[22];
  const ess = (cc, hh) => 2 * (cc * S.q1 + hh * S.q2) - (cc * cc * S[11] + 2 * cc * hh * S[12] + hh * hh * S[22]);
  return { cOnly, hOnly, c2, h2, r2c: ess(cOnly, 0) / S.qq, r2h: ess(0, hOnly) / S.qq, r2both: ess(c2, h2) / S.qq };
}
// correlation by volume: ρ̂ = Σ q/(VᵢVⱼ) / Σ x1/√(VᵢVⱼ) over the pairs whose √(wᵢₜwⱼₜ) falls in the bin
const BINS = [0.1, 1, 3, 10, 30, 100, 1e9];
function corrByVolume(P, d, par) {
  const V = (j, t) => par.c + par.s2 / d.w[j][t], num = BINS.map(() => 0), den = BINS.map(() => 0), cnt = BINS.map(() => 0);
  for (let n = 0; n < P.q.length; n++) {
    const g = Math.sqrt(P.wi[n] * P.wj[n]); let b = 0; while (g >= BINS[b + 1]) b++;
    const vv = V(P.i[n], P.t[n]) * V(P.j[n], P.t[n]);
    num[b] += P.q[n] / vv; den[b] += P.x1[n] / Math.sqrt(vv); cnt[b]++;
  }
  return BINS.slice(0, -1).map((_, b) => ({ rho: num[b] / den[b], n: cnt[b] }));
}
// year-specific shock variances c_t: E q = Σ_t' c_t' (1[t = t'] (1 − aᵢₜ − aⱼₜ) + aᵢₜ' aⱼₜ')
function yearShocks(P, d, par) {
  const T = P.T, A = Array.from({ length: T }, () => Array(T).fill(0)), bvec = Array(T).fill(0);
  const V = (j, t) => par.c + par.s2 / d.w[j][t];
  for (let n = 0; n < P.q.length; n++) {
    const om = 1 / (V(P.i[n], P.t[n]) * V(P.j[n], P.t[n])), x = Array(T).fill(0), i = P.i[n], j = P.j[n], t = P.t[n];
    for (let s = 0; s < T; s++) x[s] = P.a[i][s] * P.a[j][s] + (s === t ? 1 - P.a[i][t] - P.a[j][t] : 0);
    for (let s = 0; s < T; s++) { bvec[s] += om * x[s] * P.q[n]; for (let u = 0; u < T; u++) A[s][u] += om * x[s] * x[u]; }
  }
  return E.solve(A, bvec);
}
const pooledS2 = (d) => E.fitBS(d).sigma2;

// ---------------------------------------------------------------- the fitted predictors
function rhoZero(d) {
  const vc = E.fitVC(d), { m, wt } = E.cohortMeans(d);
  const Sig = wt.map((x, i) => wt.map((_, j) => (i === j ? vc.sigma2[i] / x : 0)));
  const t2 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((r, i) => r.map((x, j) => (i === j ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(K, t2);
  return { z, rates: E.blend(m, z, b).rates, tau2: t2 };
}
// the shock form: K = c Σₜ aᵢₜaⱼₜ off the diagonal; Kⱼⱼ = c Σ aⱼₜ² + sⱼ²/wⱼ* + τ²; sⱼ² pooled, or (perSigma) σ̃ⱼ² of corrBS less
// the shock's own share c wⱼ*(1 − Σ aⱼₜ²)/(Tⱼ − 1) that a within-company variance picks up
function shockFit(d, perSigma) {
  const P = pairModel(d), par = shockParams(P, d, pooledS2(d)), J = P.J;
  const { m, wt } = E.cohortMeans(d);
  let s2j = Array(J).fill(par.s2);
  if (perSigma) {
    const vc = E.fitVC(d), n = d.w.map((r) => r.filter((x) => x > 0).length);
    s2j = vc.sigma2.map((x, j) => Math.max(0, x - par.c * wt[j] * (1 - P.sa2[j]) / Math.max(n[j] - 1, 1)));
  }
  const Sig = Array.from({ length: J }, (_, i) => Array.from({ length: J }, (_, j) => {
    if (i === j) return par.c * P.sa2[i] + s2j[i] / wt[i];
    let s = 0; for (let t = 0; t < P.T; t++) s += P.a[i][t] * P.a[j][t]; return par.c * s;
  }));
  const t2 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((r, i) => r.map((x, j) => (i === j ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(K, t2);
  return { z, rates: E.blend(m, z, b).rates, tau2: t2, c: par.c, s2: par.s2 };
}
const FITS = {
  pool: (d) => E.fitPool(d).rates, own: (d) => E.cohortMeans(d).m, BS: (d) => E.fitBS(d).rates,
  'cBS rho0': (d) => rhoZero(d).rates, cBS: (d) => E.fitVC(d).rates, thesis: (d) => E.fitCorr(d).rates,
  'thesis diag': (d) => { const f = E.fitCorr(d), Kd = f.K.map((r, i) => r.map((x, j) => (i === j ? x : 0))), { b, z } = E.bestBlendWeights(Kd, f.tau2); return E.blend(f.means, z, b).rates; },
  shock: (d) => shockFit(d, false).rates, 'shock+sig': (d) => shockFit(d, true).rates,
};
const names = Object.keys(FITS);

// ================================================================ 1. the z distribution (years 1988-96, as fitted for the 1997 target)
const F9 = fold(9), d9 = F9.d, J9 = d9.X.length, wt9 = d9.w.map(sum);
{
  const bs = E.fitBS(d9), vc = E.fitVC(d9), sh = shockFit(d9, false), shp = shockFit(d9, true);
  console.log(`CAS Schedule P, ${LOBNAME}, lag-10 incurred loss ratio; ${cos.length} companies, ${J9} used (>= ${MINY} valid years among 1988-96 and a valid 1997 cell; cell valid if premium >= $${FLOOR}M and loss >= 0)`);
  const cells = sum(d9.w.map((r) => r.filter((x) => x > 0).length));
  console.log(`cells ${cells}; years per company 4..9: ${[4, 5, 6, 7, 8, 9].map((k) => d9.w.filter((r) => r.filter((x) => x > 0).length === k).length).join(' ')}`);
  console.log(`premium 1988-96 per company ($M) min/10/25/50/75/90/max: ${qs(wt9, 1)}`);
  console.log(`loss ratio, own means: ${qs(E.cohortMeans(d9).m)}; portfolio mean ${bs.mu.toFixed(3)}`);
  console.log(`BS    sigma2 ${bs.sigma2.toFixed(3)} tau2 ${bs.tau2.toFixed(4)}   z min/10/25/50/75/90/max: ${qs(bs.z)}`);
  console.log(`cBS   rho ${vc.rhoRaw.toFixed(3)} tau2 ${vc.tau2.toFixed(4)}   z: ${qs(vc.z)}   sigma~2: ${qs(vc.sigma2)}`);
  console.log(`shock c ${sh.c.toExponential(2)} s2 ${sh.s2.toFixed(3)} tau2 ${sh.tau2.toFixed(4)}   z: ${qs(sh.z)}`);
  console.log(`shock+sig  tau2 ${shp.tau2.toFixed(4)}   z: ${qs(shp.z)}`);
  const o = [...wt9.keys()].sort((x, y) => wt9[x] - wt9[y]), n3 = Math.floor(J9 / 3);
  const grp = [o.slice(0, n3), o.slice(n3, 2 * n3), o.slice(2 * n3)];
  console.log('z by premium tertile (small / middle / large), median [10%-90%]:');
  for (const [nm, z] of [['BS', bs.z], ['cBS', vc.z], ['shock', sh.z]]) console.log(`  ${nm.padEnd(6)} ` + grp.map((g) => `${q(g.map((j) => z[j]), 0.5).toFixed(2)} [${q(g.map((j) => z[j]), 0.1).toFixed(2)}-${q(g.map((j) => z[j]), 0.9).toFixed(2)}]`).join('   '));
  console.log(`z > 0.9: BS ${bs.z.filter((x) => x > 0.9).length}, cBS ${vc.z.filter((x) => x > 0.9).length} of ${J9}; z < 0.3: BS ${bs.z.filter((x) => x < 0.3).length}, cBS ${vc.z.filter((x) => x < 0.3).length}`);
}

// ================================================================ 2. the shape of the correlation (years 1988-96; the 1997 target never enters)
console.log('\n--- 2. between-company correlation, accident years 1988-96');
{
  const P = pairModel(d9), par = shockParams(P, d9, pooledS2(d9)), rg = pairRegress(P, d9, par), n = P.q.length;
  console.log(`pairs x years: ${n}; shock fit: c ${par.c.toExponential(2)}, s2 ${par.s2.toFixed(3)} (a $10M company: shock sd ${Math.sqrt(par.c).toFixed(3)}, noise sd ${Math.sqrt(par.s2 / 10).toFixed(3)} of loss ratio)`);
  const idx = Array.from({ length: 9 }, (_, t) => sum(d9.w.map((r, j) => r[t] * d9.X[j][t])) / sum(d9.w.map((r) => r[t])));
  console.log(`premium-weighted loss ratio by AY 1988..96 (the year effect): ${idx.map((x) => x.toFixed(3)).join(' ')}`);
  // bootstrap over companies
  const boot = [];
  const rnd = (() => { let s = 126; return () => { s = (s * 1664525 + 1013904223) % 4294967296; return s / 4294967296; }; })();
  for (let b = 0; b < B; b++) {
    const pick = Array.from({ length: J9 }, () => Math.floor(rnd() * J9));
    const db = { X: pick.map((j) => d9.X[j]), w: pick.map((j) => d9.w[j]) };
    const Pb = pairModel(db, pick), pb = shockParams(Pb, db, pooledS2(db));
    boot.push({ par: pb, rg: pairRegress(Pb, db, pb), cv: corrByVolume(Pb, db, pb), yc: yearShocks(Pb, db, pb) });
  }
  const sd = (xs0) => { const xs = xs0.filter(Number.isFinite), m = sum(xs) / xs.length; return Math.sqrt(sum(xs.map((x) => (x - m) ** 2)) / (xs.length - 1)); };
  const pm = (v, f) => `${v.toFixed(3)} ± ${sd(boot.map(f)).toFixed(3)}`;
  console.log('weighted pair-product regression  E rᵢrⱼ = c·x1 + h·x2   (SE: bootstrap over companies, B = ' + B + ')');
  console.log(`  shock only   c ${(rg.cOnly * 1e3).toFixed(2)}e-3 ± ${(sd(boot.map((x) => x.rg.cOnly)) * 1e3).toFixed(2)}e-3   weighted R² ${(100 * rg.r2c).toFixed(2)}%`);
  console.log(`  eq. (16) only h ${(rg.hOnly * 1e3).toFixed(2)}e-3 ± ${(sd(boot.map((x) => x.rg.hOnly)) * 1e3).toFixed(2)}e-3   weighted R² ${(100 * rg.r2h).toFixed(2)}%   (ρ = h/σ² = ${(rg.hOnly / par.s2).toFixed(3)})`);
  console.log(`  both         c ${(rg.c2 * 1e3).toFixed(2)}e-3 ± ${(sd(boot.map((x) => x.rg.c2)) * 1e3).toFixed(2)}e-3, h ${(rg.h2 * 1e3).toFixed(2)}e-3 ± ${(sd(boot.map((x) => x.rg.h2)) * 1e3).toFixed(2)}e-3   weighted R² ${(100 * rg.r2both).toFixed(2)}%`);
  console.log('  (R² = share of the weighted sum of squared pair products explained; pair products are very noisy, so small numbers are normal)');
  const cv = corrByVolume(P, d9, par);
  console.log('correlation by pair volume √(wᵢₜwⱼₜ) in $M  (eq. (16): flat; shock: rising)');
  cv.forEach((x, b) => console.log(`  ${String(BINS[b]).padStart(4)}-${(BINS[b + 1] > 1e8 ? '∞' : String(BINS[b + 1])).padEnd(4)} pairs ${String(x.n).padStart(6)}  ρ̂ ${x.rho.toFixed(3)} ± ${sd(boot.map((bb) => bb.cv[b].rho)).toFixed(3)}`));
  const yc = yearShocks(P, d9, par);
  console.log('year-specific shock variance c_t and the implied correlation of two $100M companies c/(c + s²/100):');
  yc.forEach((c, t) => { const s = sd(boot.map((bb) => bb.yc[t])); console.log(`  AY ${T0 + t}  c_t ${(c * 1e3).toFixed(1).padStart(6)}e-3 ± ${(s * 1e3).toFixed(1)}   ρ ${(c / (Math.max(c, 0) + par.s2 / 100)).toFixed(2)}   year effect ${(idx[t] - sum(idx) / 9 >= 0 ? '+' : '') + (idx[t] - sum(idx) / 9).toFixed(3)}`); });
  // year effects by size tertile: do small and large companies move together, with the same amplitude?
  const o = [...wt9.keys()].sort((x, y) => wt9[x] - wt9[y]), n3 = Math.floor(J9 / 3);
  const grp = [o.slice(0, n3), o.slice(n3, 2 * n3), o.slice(2 * n3)];
  const eta = grp.map((g) => Array.from({ length: 9 }, (_, t) => {
    let a = 0, b = 0; for (const j of g) if (d9.w[j][t] > 0) { a += d9.w[j][t] * (d9.X[j][t] - E.cohortMeans(d9).m[j]); b += d9.w[j][t]; } return a / b;
  }));
  const cor = (x, y) => { const mx = sum(x) / x.length, my = sum(y) / y.length; return sum(x.map((v, i) => (v - mx) * (y[i] - my))) / Math.sqrt(sum(x.map((v) => (v - mx) ** 2)) * sum(y.map((v) => (v - my) ** 2))); };
  const slope = (x, y) => { const mx = sum(x) / x.length, my = sum(y) / y.length; return sum(x.map((v, i) => (v - mx) * (y[i] - my))) / sum(x.map((v) => (v - mx) ** 2)); };
  console.log('premium-weighted year effect (mean residual) by size tertile, AY 1988..96:');
  ['small', 'middle', 'large'].forEach((nm, g) => console.log(`  ${nm.padEnd(6)} sd over years ${Math.sqrt(sum(eta[g].map((x) => x * x)) / 8).toFixed(3)}  corr with large ${cor(eta[g], eta[2]).toFixed(2)}  slope on large ${slope(eta[2], eta[g]).toFixed(2)}   ${eta[g].map((x) => x.toFixed(2)).join(' ')}`));
  // is the year effect larger than the noise of the group's weighted mean? Q = Σₜ ηₜ²/noise var, ~ χ²(8) under no shock;
  // noise var of ηₜ = Σⱼ wⱼₜ sⱼ² (1 − 2aⱼₜ + wⱼₜ/wⱼ*)... taken with sⱼ² = corrBS's σ̃ⱼ² (which the shock inflates, so Q is conservative)
  const s2v = E.fitVC(d9).sigma2, mm = E.cohortMeans(d9).m;
  const Phi = (x) => 0.5 * (1 + Math.sign(x) * Math.sqrt(1 - Math.exp(-2 * x * x / Math.PI)));
  console.log('year-effect test per tertile: Q = Σ ηₜ²/noise variance (≈ χ²₈ if no shock), p by Wilson-Hilferty:');
  ['small', 'middle', 'large'].forEach((nm, g) => {
    let Q = 0;
    for (let t = 0; t < 9; t++) {
      let nv = 0, W = 0;
      for (const j of grp[g]) if (d9.w[j][t] > 0) { const a = d9.w[j][t] / wt9[j]; nv += d9.w[j][t] * s2v[j] * (1 - 2 * a + d9.w[j][t] / wt9[j]); W += d9.w[j][t]; }
      Q += eta[g][t] ** 2 / (nv / (W * W));
    }
    const zz = (Math.cbrt(Q / 8) - (1 - 2 / 72)) / Math.sqrt(2 / 72);
    console.log(`  ${nm.padEnd(6)} Q ${Q.toFixed(1)}  p ${(1 - Phi(zz)).toFixed(4)}`);
  });
  // the shock among the large companies only (top tertile): pair regression, bootstrap over those companies
  {
    const dL = { X: grp[2].map((j) => d9.X[j]), w: grp[2].map((j) => d9.w[j]) }, PL = pairModel(dL), pL = shockParams(PL, dL, pooledS2(dL)), rL = pairRegress(PL, dL, pL);
    const bl = [], JL = dL.X.length;
    for (let b = 0; b < B; b++) {
      const pick = Array.from({ length: JL }, () => Math.floor(rnd() * JL)), db = { X: pick.map((j) => dL.X[j]), w: pick.map((j) => dL.w[j]) };
      const Pb = pairModel(db, pick), pb = shockParams(Pb, db, pooledS2(db)), rb = pairRegress(Pb, db, pb); bl.push([rb.cOnly, rb.hOnly]);
    }
    const typW = q(grp[2].map((j) => wt9[j] / 9), 0.5);
    console.log(`large tertile only (${JL} companies, median premium $${typW.toFixed(0)}M a year): shock c ${(rL.cOnly * 1e3).toFixed(2)}e-3 ± ${(sd(bl.map((x) => x[0])) * 1e3).toFixed(2)}e-3 (R² ${(100 * rL.r2c).toFixed(2)}%), eq.(16) h ${(rL.hOnly * 1e3).toFixed(1)}e-3 ± ${(sd(bl.map((x) => x[1])) * 1e3).toFixed(1)}e-3 (R² ${(100 * rL.r2h).toFixed(2)}%); implied ρ at $${typW.toFixed(0)}M: ${(rL.cOnly / (rL.cOnly + pL.s2 / typW)).toFixed(2)} (pooled σ² ${pL.s2.toFixed(2)})`);
  }
  // engine's corrBS rho, raw and with the year effect divided out (as S86)
  const mi = sum(idx) / 9, dt = { X: d9.X.map((r) => r.map((x, t) => x * mi / idx[t])), w: d9.w };
  console.log(`engine fitVC: rho-hat ${E.fitVC(d9).rhoRaw.toFixed(3)}; after dividing the weighted year index out ${E.fitVC(dt).rhoRaw.toFixed(3)}`);
}

// ================================================================ 3. held out
console.log('\n--- 3. held out: fit AY 1988..k-1, predict AY k (lag-10 loss ratio); MSE relative to BS = 100');
console.log('premium-weighted unless noted; Δ = method − BS in % of BS MSE (± SE from the paired company differences)');
function score(rates, y, w, ids) {
  const e2 = ids.map((j) => (rates[j] - y[j]) ** 2), ww = ids.map((j) => w[j]);
  return { e2, ww, mse: sum(e2.map((x, i) => x * ww[i])) / sum(ww) };
}
function deltaSE(a, b, ww) { // weighted mean of (a − b) with ratio-estimator SE, in units of weighted mean b
  const W = sum(ww), dm = sum(a.map((x, i) => (x - b[i]) * ww[i])) / W, mb = sum(b.map((x, i) => x * ww[i])) / W;
  const se = Math.sqrt(sum(a.map((x, i) => (ww[i] * ((x - b[i]) - dm)) ** 2))) / W;
  return [100 * dm / mb, 100 * se / mb];
}
const R = {};
for (const k of [5, 6, 7, 8, 9]) {
  const { ids, d } = fold(k), y = ids.map((j) => XF[j][k]), w = ids.map((j) => WF[j][k]), wt = d.w.map(sum);
  const med = q(wt, 0.5), small = ids.map((_, i) => i).filter((i) => wt[i] < med), all = ids.map((_, i) => i);
  const res = {};
  for (const nm of names) res[nm] = FITS[nm](d);
  console.log(`\nk = ${k} (AY ${T0 + k}): J = ${ids.length}, target premium $${sum(w).toFixed(0)}M; BS z median ${q(E.fitBS(d).z, 0.5).toFixed(2)}`);
  const ord = all.slice().sort((x, y) => wt[x] - wt[y]), n3 = Math.floor(ord.length / 3);
  const tert = [ord.slice(0, n3), ord.slice(n3, 2 * n3), ord.slice(2 * n3)];
  for (const [lab, set, ww] of [['premium-weighted, all', all, w], ['premium-weighted, small half', small, w], ['unweighted, all', all, w.map(() => 1)], ['unweighted, small half', small, w.map(() => 1)],
    ['premium-weighted, small third', tert[0], w], ['premium-weighted, middle third', tert[1], w], ['premium-weighted, large third', tert[2], w]]) {
    const E2 = {}; for (const nm of names) E2[nm] = set.map((i) => (res[nm][i] - y[i]) ** 2);
    const wsub = set.map((i) => ww[i]), bsm = sum(E2.BS.map((x, i) => x * wsub[i])) / sum(wsub);
    const line = names.map((nm) => {
      const m = sum(E2[nm].map((x, i) => x * wsub[i])) / sum(wsub);
      if (nm === 'BS') return `BS ${(100).toFixed(0)}`;
      const [dl, se] = deltaSE(E2[nm], E2.BS, wsub);
      return `${nm} ${(100 * m / bsm).toFixed(1)}(${dl >= 0 ? '+' : ''}${dl.toFixed(1)}±${se.toFixed(1)})`;
    });
    console.log(`  ${lab.padEnd(30)} BS mse ${bsm.toFixed(4)} | ${line.join('  ')}`);
    const key = lab; R[key] = R[key] || {}; for (const nm of names) { R[key][nm] = R[key][nm] || { a: [], b: [], w: [] }; R[key][nm].a.push(...E2[nm]); R[key][nm].b.push(...E2.BS); R[key][nm].w.push(...wsub); }
  }
}
console.log('\nstacked over k = 5..9 (company-folds treated as independent; the same company appears in several folds, so the SE is optimistic):');
for (const lab of Object.keys(R)) {
  const b = R[lab].BS, bsm = sum(b.a.map((x, i) => x * b.w[i])) / sum(b.w);
  console.log(`  ${lab.padEnd(30)} ` + names.filter((nm) => nm !== 'BS').map((nm) => {
    const r = R[lab][nm], m = sum(r.a.map((x, i) => x * r.w[i])) / sum(r.w), [dl, se] = deltaSE(r.a, r.b, r.w);
    return `${nm} ${(100 * m / bsm).toFixed(1)}(${dl >= 0 ? '+' : ''}${dl.toFixed(1)}±${se.toFixed(1)})`;
  }).join('  '));
}
console.log('\ncontrast, stacked: Δ vs corrBS (not BS), in % of corrBS MSE ± SE:');
for (const lab of ['premium-weighted, small half', 'premium-weighted, small third', 'premium-weighted, middle third', 'premium-weighted, large third']) {
  console.log(`  ${lab.padEnd(32)} ` + ['cBS rho0', 'thesis', 'thesis diag', 'shock+sig'].map((nm) => { const [dl, se] = deltaSE(R[lab][nm].a, R[lab].cBS.a, R[lab].cBS.w); return `${nm} ${dl >= 0 ? '+' : ''}${dl.toFixed(1)}±${se.toFixed(1)}`; }).join('  '));
}
