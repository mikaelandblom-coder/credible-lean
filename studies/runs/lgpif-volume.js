// S111 (practice): does a better credibility volume pay held out? LGPIF by coverage (S109–S110's data), per-coverage
// (split) Bühlmann–Straub with four volume rules, all fitted inside each training fold (no hand-set values):
//   amount  : volume = the coverage amount v (the usual exposure base; noise per $M ∝ 1/v);
//   v^α     : volume v^α_k, α_k fitted on the training years (lgpif-coverage.js fitAlpha; S110: noise per $M ∝ v^−α);
//   cap     : each cell's yearly loss capped at c_k, the excess spread over all entities per $M (Gisler 1980's
//             portfolio truncation), c_k chosen among quantiles {50, 75, 90, 95, 99, 100}% of the positive training
//             cell losses by inner leave-one-year-out (Poisson deviance on dollars);
//   cap+v^α : both.
// Collective per coverage: the balanced rate ΣL/Σv (capped part + pooled excess). Within S = Σ u(x − x̄)²/Σ(n − 1),
// between λ: Bühlmann–Gisler's estimator on the u-weighted entity means, truncated at 0; z = λ/(λ + S/Σ_t u).
// First Finding 65's level share M/(M + N) per coverage (scalar, the training fit as truth). Held out: leave one year
// out, dollars per entity, Poisson deviance (total package and per coverage), pool = 100; paired differences against
// 'amount' with entity-clustered SEs; entity bootstrap of the whole procedure (refits, NB draws).
// Run: node studies/runs/lgpif-volume.js   (NB=0 skips the bootstrap)
'use strict';
const { fitAlpha, V0, L0, COV, P, YEARS, T, J0 } = require('./lgpif-coverage.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const pd = (m, y) => 2 * ((y > 0 ? y * Math.log(y / m) : 0) - (y - m));
const QS = [0.5, 0.75, 0.9, 0.95, 0.99, 1];
const METHODS = ['pool', 'amount', 'v^α', 'cap', 'cap+v^α'];

// scalar BS for coverage k on training years tr; returns per-entity rate per $M (the pool rate where no history)
function bs(V, L, k, tr, alpha, cap) {
  const J = V.length;
  let Ls = 0, Lc = 0, Vs = 0;
  for (let j = 0; j < J; j++) for (const t of tr) if (V[j][t][k] > 0) { Vs += V[j][t][k]; Ls += L[j][t][k]; Lc += Math.min(L[j][t][k], cap); }
  const mu = Lc / Vs, ex = (Ls - Lc) / Vs;
  const W = Array(J).fill(0), xb = Array(J).fill(0); let Snum = 0, Sden = 0;
  for (let j = 0; j < J; j++) {
    const ts = tr.filter((t) => V[j][t][k] > 0); if (!ts.length) continue;
    const u = ts.map((t) => V[j][t][k] ** alpha), x = ts.map((t) => Math.min(L[j][t][k], cap) / V[j][t][k]);
    W[j] = sum(u); xb[j] = sum(u.map((w, i) => w * x[i])) / W[j];
    if (ts.length > 1) { Snum += sum(u.map((w, i) => w * (x[i] - xb[j]) ** 2)); Sden += ts.length - 1; }
  }
  const S = Snum / Sden, act = [...W.keys()].filter((j) => W[j] > 0), Ja = act.length, Wt = sum(act.map((j) => W[j]));
  const xw = sum(act.map((j) => W[j] * xb[j])) / Wt;
  const B = sum(act.map((j) => W[j] / Wt * (xb[j] - xw) ** 2));
  const c = (Ja - 1) / Ja / sum(act.map((j) => W[j] / Wt * (1 - W[j] / Wt)));
  const lam = Math.max(0, c * (B * Ja / (Ja - 1) - S * Ja / Wt));
  const z = W.map((w) => (w > 0 && lam > 0 ? lam / (lam + S / w) : 0));
  return { rate: xb.map((x, j) => mu + z[j] * (x - mu) + ex), mu, ex, S, lam, z, W };
}
// cap for coverage k chosen by inner leave-one-year-out on tr
function chooseCap(V, L, k, tr, alpha) {
  const pos = []; for (let j = 0; j < V.length; j++) for (const t of tr) if (L[j][t][k] > 0 && V[j][t][k] > 0) pos.push(L[j][t][k]);
  pos.sort((a, b) => a - b);
  const caps = QS.map((q) => (q === 1 ? Infinity : pos[Math.floor(q * (pos.length - 1))]));
  let best = Infinity, bc = Infinity;
  for (const cp of caps) {
    let d = 0;
    for (const h of tr) { const inner = tr.filter((t) => t !== h), f = bs(V, L, k, inner, alpha, cp);
      for (let j = 0; j < V.length; j++) if (V[j][h][k] > 0) d += pd(V[j][h][k] * f.rate[j], L[j][h][k]); }
    if (d < best) { best = d; bc = cp; }
  }
  return bc;
}
// one full leave-one-year-out pass on data (V, L): per entity per method, deviance on the total and per coverage
function loyo(V, L, info) {
  const J = V.length, dT = METHODS.map(() => Array(J).fill(0)), dK = METHODS.map(() => COV.map(() => Array(J).fill(0)));
  for (let h = 0; h < T; h++) {
    const tr = [...Array(T).keys()].filter((t) => t !== h), al = fitAlpha(V, L, tr);
    const rates = METHODS.map(() => COV.map(() => null));
    for (let k = 0; k < P; k++) {
      const a1 = bs(V, L, k, tr, 1, Infinity), aa = bs(V, L, k, tr, al[k], Infinity);
      const c1 = chooseCap(V, L, k, tr, 1), ca = chooseCap(V, L, k, tr, al[k]);
      const f1 = bs(V, L, k, tr, 1, c1), fa = bs(V, L, k, tr, al[k], ca);
      rates[0][k] = a1.rate.map(() => a1.mu + a1.ex); rates[1][k] = a1.rate; rates[2][k] = aa.rate; rates[3][k] = f1.rate; rates[4][k] = fa.rate;
      if (info) info.push({ h, k, alpha: al[k], cap1: c1, capA: ca, z1: a1, za: aa });
    }
    for (let j = 0; j < J; j++) {
      const held = [...Array(P).keys()].filter((k) => V[j][h][k] > 0); if (!held.length) continue;
      const y = sum(held.map((k) => L[j][h][k]));
      METHODS.forEach((_, m) => {
        const p = held.map((k) => V[j][h][k] * rates[m][k][j]);
        dT[m][j] += pd(sum(p), y);
        held.forEach((k, i) => { dK[m][k][j] += pd(p[i], L[j][h][k]); });
      });
    }
  }
  return { dT, dK };
}
const rel = (d) => METHODS.map((_, m) => 100 * sum(d[m]) / sum(d[0]));

// ---- Finding 65's level share per coverage (all five years as truth, next year's amounts = 2010's)
const all = [0, 1, 2, 3, 4], alAll = fitAlpha(V0, L0, all);
console.log(`LGPIF by coverage, ${J0} entities, ${YEARS[0]}–${YEARS[T - 1]}; fitted α (all years): ${COV.map((c, k) => `${c} ${alAll[k].toFixed(2)}`).join(', ')}`);
console.log("Finding 65's level share M/(M + N) of per-coverage credibility, scalar fit as truth (1/premium weights):");
for (const [name, alf] of [['amount', () => 1], ['v^α', (k) => alAll[k]]]) {
  let Mt = 0, Nt = 0; const per = [];
  for (let k = 0; k < P; k++) {
    const f = bs(V0, L0, k, all, alf(k), Infinity); let M = 0, N = 0;
    for (let j = 0; j < J0; j++) { const v = V0[j][T - 1][k]; if (!(v > 0)) continue; const prem = v * f.mu;
      M += v * v * (f.W[j] > 0 ? f.lam * (1 - f.z[j]) : f.lam) / prem; N += v * v * f.S / v ** alf(k) / prem; }
    per.push(`${COV[k]} ${(100 * M / (M + N)).toFixed(1)}% (λ/μ² ${(f.lam / f.mu ** 2).toFixed(2)})`); Mt += M; Nt += N;
  }
  console.log(`  ${name.padEnd(7)} all coverages ${(100 * Mt / (Mt + Nt)).toFixed(1)}%: ${per.join(', ')}`);
}

// ---- held out
const info = [], R = loyo(V0, L0, info);
console.log('\nfitted per fold (held-out year: α, cap amount / cap v^α in $k, z volume-weighted mean, amount / v^α):');
for (let k = 0; k < P; k++) console.log(`  ${COV[k]}: ` + info.filter((r) => r.k === k).map((r) => {
  const med = (f) => (sum(f.z.map((z, j) => z * f.W[j])) / sum(f.W)).toFixed(2); // volume-weighted mean z
  const kc = (c) => (c === Infinity ? '∞' : (c / 1e3).toFixed(0)); return `${YEARS[r.h]} α ${r.alpha.toFixed(2)} cap ${kc(r.cap1)}/${kc(r.capA)} z ${med(r.z1)}/${med(r.za)}`; }).join('; '));
console.log('\nheld out (leave one year out), Poisson deviance on dollars, pool = 100:');
console.log('            ' + METHODS.map((m) => m.padStart(10)).join(''));
console.log('total       ' + rel(R.dT).map((x) => x.toFixed(1).padStart(10)).join(''));
for (let k = 0; k < P; k++) console.log(`${COV[k].padEnd(12)}` + rel(R.dK.map((d) => d[k])).map((x) => x.toFixed(1).padStart(10)).join(''));
// paired, entity-clustered SE against 'amount'
const clus = (d, m) => { const x = d[m].map((v, j) => v - d[1][j]), n = x.length, mm = sum(x) / n;
  return [100 * sum(x) / sum(d[0]), 100 * Math.sqrt(n * sum(x.map((v) => (v - mm) ** 2)) / (n - 1)) / sum(d[0])]; };
console.log('\ndifference to amount (points of pool), ± entity-clustered SE:');
for (const [lab, d] of [['total', R.dT], ...COV.map((c, k) => [c, R.dK.map((x) => x[k])])])
  console.log(`  ${lab.padEnd(6)} ` + [2, 3, 4].map((m) => { const [a, e] = clus(d, m); return `${METHODS[m]} ${a.toFixed(2)} ± ${e.toFixed(2)}`; }).join('   '));

// ---- entity bootstrap of the whole procedure (refits)
const NB = +(process.env.NB ?? 100);
if (NB > 0) {
  let s = 20261202; const rng = () => { s |= 0; s = (s + 0x6D2B79F5) | 0; let t = Math.imul(s ^ (s >>> 15), 1 | s); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  const draws = [];
  for (let b = 0; b < NB; b++) {
    const pick = V0.map(() => Math.floor(rng() * J0)), r = loyo(pick.map((j) => V0[j]), pick.map((j) => L0[j]));
    draws.push([rel(r.dT), ...COV.map((_, k) => rel(r.dK.map((d) => d[k])))]);
  }
  const q = (a, p) => { const x = [...a].sort((u, v) => u - v); return x[Math.min(x.length - 1, Math.floor(p * x.length))]; };
  console.log(`\nentity bootstrap (${NB} draws, every fit redone): difference to amount, median [5%, 95%], share of draws better:`);
  ['total', ...COV].forEach((lab, i) => console.log(`  ${lab.padEnd(6)} ` + [2, 3, 4].map((m) => {
    const d = draws.map((r) => r[i][m] - r[i][1]); return `${METHODS[m]} ${q(d, 0.5).toFixed(2)} [${q(d, 0.05).toFixed(2)}, ${q(d, 0.95).toFixed(2)}] ${Math.round(100 * d.filter((x) => x < 0).length / NB)}%`; }).join('   ')));
}
