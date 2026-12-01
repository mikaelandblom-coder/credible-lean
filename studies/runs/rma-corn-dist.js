// S107: a distance-structured noise correlation on the crop data (data and part 1: studies/runs/rma-corn.js; the
// held-out frame of studies/runs/rma-corn-loyo.js). Per state (cohorts = its counties, states with ≥ MINJ counties),
// leave one year out (or fit on the WIN years before it), predict each county's loss cost in the held-out year;
// liability-weighted squared error and Poisson deviance, pool = 100, paired SE against BS with years as replicates.
// Fits (besides pool, BS and corrBS with ρ = 0, as S106):
//   dist / dist BLUP: the thesis model (σⱼ²/wⱼₜ per county, the σ̃ⱼ² of corrBS) with a noise correlation by
//     distance, ρᵢⱼ = r∞ + r₀·exp(−dᵢⱼ/R) (i ≠ j), fitted by least squares on the pair estimates ρ̂ᵢⱼ (thesis §2.8,
//     eq. (39) with σ̃; Poon & Lu 2015 fit an exponential covariogram to binned ρ̂ by WLS; here per pair, no bins),
//     R on a log grid 10–2000 km, r∞ ≥ 0, r₀ ≥ 0, r∞ + r₀ ≤ 1: then ρ = (1 − r∞ − r₀)I + r∞11ᵀ + r₀E with
//     E = exp(−d/R) positive semidefinite (the exponential is a valid correlation on the sphere with great-circle
//     distance, Gneiting 2013), so ρ ⪰ 0 and K̂ ≻ 0 (Finding 1) with no projection. τ̂² by eq. (40) on that Σ̂.
//     Then the blend (eq. (26), GLS b) and the plug-in BLUP (Finding 18) on K̂.
//   RMA: RMA's county rule (literature §10ai, Coble et al. 2010): Z = w/(w + v/a), v the county's own
//     σ̂ⱼ² (per unit liability), a the variance of the county means within its circle (the county and the
//     counties that border or corner it, any state), complement the circle's liability-weighted loss cost.
//     Not modelled: RMA's 80th-percentile loss cap, net acres for P (liability here), the decision tree.
// Fit data: raw, or with each state's multiplicative year index divided out (fit years only), as S106.
// Run: node studies/runs/rma-corn-dist.js [MINJ=30] [WIN=0]   (its fits are reused by rma-corn-thin.js)
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const D = require('./rma-corn.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const MINJ = +(process.argv[2] || 30), WIN = +(process.argv[3] || 0), T = D.T, C = D.C, NJ = D.J;

// ---------------------------------------------------------------- neighbours (border or corner) from the TopoJSON
const topo = JSON.parse(fs.readFileSync(path.join(__dirname, '../data/rma/counties-10m.json'), 'utf8'));
const idx = new Map(C.map((c, j) => [c.fips, j]));
const ends = topo.arcs.map((arc) => {   // delta-encoded quantized points: first and last absolute positions
  let x = 0, y = 0; const pts = arc.map(([dx, dy]) => [(x += dx), (y += dy)]);
  return [pts[0].join(','), pts[pts.length - 1].join(',')];
});
const byPoint = new Map();
for (const g of topo.objects.counties.geometries) {
  const j = idx.get(g.id); if (j === undefined) continue;
  const polys = g.type === 'Polygon' ? [g.arcs] : g.type === 'MultiPolygon' ? g.arcs : [];
  for (const p of polys) for (const r of p) for (const a of r) for (const k of ends[a >= 0 ? a : ~a]) {
    if (!byPoint.has(k)) byPoint.set(k, new Set()); byPoint.get(k).add(j);
  }
}
const nbr = C.map(() => new Set());
for (const s of byPoint.values()) for (const a of s) for (const b of s) if (a !== b) nbr[a].add(b);

// ---------------------------------------------------------------- year index (per state, multiplicative)
function adjustAll(keep) {   // fit years `keep`: each state's index from its counties, these years only
  const out = C.map(() => keep.map(() => 0));
  D.states.forEach((_, s) => {
    const g = C.map((_, j) => j).filter((j) => D.sid[j] === s);
    const ix = keep.map((t) => sum(g.map((j) => C[j].w[t] * C[j].X[t])) / sum(g.map((j) => C[j].w[t])));
    const mi = sum(ix) / keep.length;
    for (const j of g) keep.forEach((t, i) => { out[j][i] = ix[i] > 0 ? C[j].X[t] * mi / ix[i] : C[j].X[t]; });
  });
  return out;
}

// ---------------------------------------------------------------- fits
const RGRID = Array.from({ length: 31 }, (_, i) => 10 * Math.pow(200, i / 30));
function distFit(data, dist) {
  const vc = E.fitVC(data), { m, wt } = E.cohortMeans(data), J = m.length, n = data.w[0].length;
  const sg = vc.sigma2.map(Math.sqrt);
  // pair estimates ρ̂ᵢⱼ = Qᵢⱼ / (σ̃ᵢσ̃ⱼ((T − 2) + Sᵢⱼ²/(wᵢ*wⱼ*)))
  const S = [], P = [];
  for (let i = 0; i < J; i++) { S.push([]); for (let k = 0; k < J; k++) { let s = 0; for (let t = 0; t < n; t++) s += Math.sqrt(data.w[i][t] * data.w[k][t]); S[i].push(s); } }
  for (let i = 0; i < J; i++) for (let k = i + 1; k < J; k++) {
    let q = 0; for (let t = 0; t < n; t++) q += Math.sqrt(data.w[i][t] * data.w[k][t]) * (data.X[i][t] - m[i]) * (data.X[k][t] - m[k]);
    P.push([dist[i][k], q / (sg[i] * sg[k] * ((n - 2) + S[i][k] ** 2 / (wt[i] * wt[k])))]);
  }
  // least squares in (r∞, r₀) for each R, under r∞, r₀ ≥ 0, r∞ + r₀ ≤ 1 (checked on the vertices and edges)
  let best = null;
  for (const R of RGRID) {
    const e = P.map(([d]) => Math.exp(-d / R)), y = P.map((p) => p[1]);
    const N = P.length, se = sum(e), see = sum(e.map((x) => x * x)), sy = sum(y), sey = sum(e.map((x, i) => x * y[i])), syy = sum(y.map((x) => x * x));
    const loss = (a, b) => syy - 2 * a * sy - 2 * b * sey + a * a * N + 2 * a * b * se + b * b * see;
    const cl = (x) => Math.min(1, Math.max(0, x));
    const det = N * see - se * se;
    const cands = [[0, 0], [cl(sy / N), 0], [0, cl(sey / see)]];
    if (det > 0) cands.push([(see * sy - se * sey) / det, (N * sey - se * sy) / det]);
    // edge r∞ + r₀ = 1: a = 1 − b
    const f0 = loss(1, 0), f5 = loss(0.5, 0.5), f1 = loss(0, 1), A2 = 2 * (f0 - 2 * f5 + f1), B1 = -3 * f0 + 4 * f5 - f1;
    const bb = A2 > 0 ? cl(-B1 / (2 * A2)) : 0; cands.push([1 - bb, bb]);
    for (const [a, b] of cands) {
      if (a < 0 || b < 0 || a + b > 1 + 1e-12) continue;
      const L = loss(a, b); if (!best || L < best.L) best = { L, a, b, R };
    }
  }
  const rho = (i, k) => (i === k ? 1 : best.a + best.b * Math.exp(-dist[i][k] / best.R));
  const Sig = m.map((_, i) => m.map((_, k) => sg[i] * sg[k] * rho(i, k) * S[i][k] / (wt[i] * wt[k])));
  const t2 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((r, i) => r.map((x, k) => (i === k ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(K, t2);
  const blend = E.blend(m, z, b).rates;
  const blup = m.map((_, j) => { const d = E.blupWeight(K, t2, j); return sum(d.map((x, i) => x * m[i])); });
  return { blend, blup, par: best, t2, K, wt, sigma2: vc.sigma2 };
}
function rhoZero(data) {   // corrBS with ρ = 0 (as S86, S106)
  const vc = E.fitVC(data), { m, wt } = E.cohortMeans(data);
  const Sig = wt.map((x, i) => wt.map((_, j) => (i === j ? vc.sigma2[i] / x : 0)));
  const t2 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((r, i) => r.map((x, j) => (i === j ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(K, t2);
  return E.blend(m, z, b).rates;
}
function rmaRule(js, Xall, Wall) {   // per county of the state: circle = itself + neighbours (any state)
  const mean = (j) => sum(Xall[j].map((x, t) => Wall[j][t] * x)) / sum(Wall[j]);
  return js.map((j) => {
    const circ = [j, ...nbr[j]], n = Xall[j].length, wj = sum(Wall[j]), mj = mean(j);
    const v = sum(Xall[j].map((x, t) => Wall[j][t] * (x - mj) ** 2)) / (n - 1);
    const ms = circ.map(mean), mm = sum(ms) / ms.length;
    const a = circ.length > 1 ? sum(ms.map((x) => (x - mm) ** 2)) / (ms.length - 1) : 0;
    const comp = sum(circ.map((k) => sum(Xall[k].map((x, t) => Wall[k][t] * x)))) / sum(circ.map((k) => sum(Wall[k])));
    const Z = a > 0 ? wj / (wj + v / a) : 1;
    return Z * mj + (1 - Z) * comp;
  });
}

module.exports = { distFit, rhoZero, rmaRule, adjustAll, nbr };
if (require.main === module) {
const names = ['pool', 'BS', 'cBS r=0', 'RMA', 'dist', 'dist BLUP'];
const LOSS = { se: (p, y) => (p - y) ** 2, pd: (p, y) => 2 * ((y > 0 ? y * Math.log(y / Math.max(p, 1e-9)) : 0) - (y - p)) };
const big = D.states.map((s, i) => ({ s, js: D.sid.map((x, j) => (x === i ? j : -1)).filter((j) => j >= 0) })).filter((g) => g.js.length >= MINJ);
for (const g of big) g.dist = g.js.map((i) => g.js.map((k) => D.km(C[i], C[k])));
console.log(WIN ? `fit window: the ${WIN} years before each held-out year (held out ${D.Y0 + WIN}–${D.Y0 + T - 1})` : 'leave one year out (fit on the other 23)');
console.log(`states with ≥ ${MINJ} counties: ${big.map((g) => `${g.s} ${g.js.length}`).join(', ')}`);
const nn = big.flatMap((g) => g.js.map((j) => nbr[j].size));
console.log(`circle: neighbours per county (border or corner, among the ${NJ} counties) median ${nn.sort((a, b) => a - b)[nn.length >> 1]}, none for ${nn.filter((x) => x === 0).length}`);

const tot = {}, perYear = {}, pars = {};
for (let h = WIN; h < T; h++) {
  const keep = WIN ? [...Array(WIN).keys()].map((i) => h - WIN + i) : [...Array(T).keys()].filter((t) => t !== h);
  const Wall = C.map((c) => keep.map((t) => c.w[t]));
  const Xadj = adjustAll(keep), Xraw = C.map((c) => keep.map((t) => c.X[t]));
  for (const adj of [false, true]) {
    const Xall = adj ? Xadj : Xraw;
    for (const g of big) {
      const data = { X: g.js.map((j) => Xall[j]), w: g.js.map((j) => Wall[j]) };
      const y = g.js.map((j) => C[j].X[h]), w = g.js.map((j) => C[j].w[h]);
      const df = distFit(data, g.dist);
      const pk = `${g.s} ${adj ? 'adj' : 'raw'}`; (pars[pk] = pars[pk] || []).push(df.par);
      const R = [E.fitPool(data).rates, E.fitBS(data).rates, rhoZero(data), rmaRule(g.js, Xall, Wall), df.blend, df.blup];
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
const med = (a) => { const s = [...a].sort((x, y) => x - y); return s[s.length >> 1]; };
console.log('\nfitted correlation by distance, ρ = r∞ + r₀·exp(−d/R), median over fits:  state: raw r∞ r₀ R | adj r∞ r₀ R');
for (const g of big) {
  const f = (k) => { const p = pars[`${g.s} ${k}`]; return `${med(p.map((x) => x.a)).toFixed(2)} ${med(p.map((x) => x.b)).toFixed(2)} ${med(p.map((x) => x.R)).toFixed(0).padStart(4)}`; };
  console.log(`  ${g.s.padEnd(3)} raw ${f('raw')}  | adj ${f('adj')}`);
}
const sd = (a) => { const m = sum(a) / a.length; return Math.sqrt(sum(a.map((x) => (x - m) ** 2)) / (a.length - 1)); };
const iBS = names.indexOf('BS');
for (const L of ['se', 'pd']) {
  console.log(`\n${L === 'se' ? 'squared error' : 'Poisson deviance'}, liability-weighted, all states and held-out years, pool = 100;  (± SE of the difference to BS, years as replicates)`);
  console.log('             ' + names.map((n) => n.padStart(14)).join(''));
  for (const key of ['raw abs', 'raw rel', 'adj abs', 'adj rel']) {
    const p = tot[key][L][0];
    console.log(`  ${key}    ` + names.map((n, i) => {
      const d = perYear[key][L][i].map((v, t) => v - perYear[key][L][iBS][t]).slice(WIN);
      return `${(100 * tot[key][L][i] / p).toFixed(1)} ±${(100 * Math.sqrt(d.length) * sd(d) / p).toFixed(1)}`.padStart(14);
    }).join(''));
  }
}

// The price of ignoring the correlation if the fitted K̂ (all 24 years) were the truth (Findings 18–20,
// E.correlationPrice): liability-weighted level MSE of the BLUP, the best blend and BS with the true variances
// ("ignore"), and the level MSE of the BLUP as a share of the next year's noise variance (σ̃ⱼ²/wⱼ per year).
if (!WIN) {
  console.log('\nif K̂ (dist, all 24 years) were true: level MSE of blend / BLUP and ignore / BLUP, Finding 19\'s bound, BLUP level MSE as % of a year\'s noise');
  const all = [...Array(T).keys()];
  for (const adj of [false, true]) {
    const Xall = adj ? adjustAll(all) : C.map((c) => c.X), Wall = C.map((c) => c.w);
    const rows = [];
    for (const g of big) {
      const df = distFit({ X: g.js.map((j) => Xall[j]), w: g.js.map((j) => Wall[j]) }, g.dist);
      const pr = E.correlationPrice(df.K, df.t2, df.wt), W = pr.weighted;
      const noise = sum(df.wt.map((x, j) => x * df.sigma2[j] / (x / T))) / sum(df.wt);
      rows.push(`${g.s} ${(W.blend / W.best).toFixed(3)} ${(W.ignore / W.best).toFixed(3)} ${pr.bound.toFixed(1)} ${(100 * W.best / noise).toFixed(1)}%`);
    }
    console.log(`  ${adj ? 'adj' : 'raw'}: ` + rows.join(' | '));
  }
}
}
