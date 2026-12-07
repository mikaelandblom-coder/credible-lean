// S143: a pooled development pattern as a common shock across cohorts (Finding 91).
// Additive model, variance proportional to the pattern, fixed levels m_j (no level
// variance: the pattern part is level-free to first order). Checks the first-order
// pattern covariance Gamma and the bias of the off-diagonal shock estimator C^_12
// (Handbook, Estimating shock and process noise) with C = 0 (no market shock).
// Normal noise is used only to draw; the claims are moment statements.
// Run: node studies/runs/pattern-shock.js [draws]
'use strict';
const N = +(process.argv[2] || 20000);
let seed = 12345;
function rnd() {   // mulberry32
  seed = (seed + 0x6D2B79F5) | 0; let t = seed;
  t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}
function gauss() { let u = 0; while (u === 0) u = rnd(); return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * rnd()); }

function run({ name, Y, J, m, w, s2, pooled, wts }) {
  const T = Y.length;                       // years t = 0 (oldest) .. T-1; ages a_t = T - t
  const age = t => T - t;
  const p = t => Y[age(t) - 1];
  // first-order Gamma (pooled or per cohort): increment of Var delta at factor k (ages k -> k+1)
  const incr = (cohorts) => {
    const g = new Array(T).fill(0);
    for (let k = 1; k < T; k++) {
      let S = 0, M = 0;
      for (const j of cohorts) for (let t = 0; t < T; t++) if (age(t) > k) { S += w * s2; M += m[j] * w; }
      g[k] = S / (M * M) * (1 / Y[k - 1] - 1 / Y[k]);
    }
    return g;
  };
  const varDelta = (g, t) => { let v = 0; for (let k = age(t); k < T; k++) v += g[k]; return v; };
  const Gam = (g) => [...Array(T)].map((_, t) => [...Array(T)].map((_, s) => varDelta(g, Math.min(t, s))));
  const G = pooled ? Gam(incr([...Array(J).keys()])) : null;
  // weights a_t (same for every cohort): 'equal' or 'wp' (volume w*p, Finding 89)
  const a = [...Array(T)].map((_, t) => wts === 'equal' ? 1 : p(t));
  const sa = a.reduce((x, y) => x + y, 0); for (let t = 0; t < T; t++) a[t] /= sa;
  // predicted E C^_12 bias (off-diagonal, a_1 = a_2 = a): m1 m2 sum_t (e_t-a)'G(e_t-a) / sum_t d_t
  let pred = 0;
  if (pooled) {
    let num = 0;
    for (let t = 0; t < T; t++) for (let u = 0; u < T; u++) for (let v = 0; v < T; v++)
      num += ((u === t) - a[u]) * G[u][v] * ((v === t) - a[v]);
    const saa = a.reduce((x, y) => x + y * y, 0);
    pred = m[0] * m[1] * num / (T - 2 + T * saa);
  }
  // simulate
  let sumC = 0, sumC2 = 0;
  const cov = [...Array(T)].map(() => new Array(T).fill(0));    // Cov(e_1t, e_2s), centred at the end
  const mean1 = new Array(T).fill(0), mean2 = new Array(T).fill(0);
  const y = Y.map((c, k) => c - (k ? Y[k - 1] : 0));
  for (let d = 0; d < N; d++) {
    const C = [];   // C[j][t][k] cumulative, k = 0..age-1
    for (let j = 0; j < J; j++) { C.push([]); for (let t = 0; t < T; t++) {
      const row = []; let c = 0;
      for (let k = 0; k < age(t); k++) { c += m[j] * w * y[k] + Math.sqrt(w * s2 * y[k]) * gauss(); row.push(c); }
      C[j].push(row); } }
    const pHat = (cohorts) => {           // p^_t from link ratios on the given cohorts
      const f = new Array(T).fill(1);
      for (let k = 1; k < T; k++) { let nu = 0, de = 0;
        for (const j of cohorts) for (let t = 0; t < T; t++) if (age(t) > k) { nu += C[j][t][k]; de += C[j][t][k - 1]; }
        f[k] = nu / de; }
      return [...Array(T)].map((_, t) => { let q = 1; for (let k = age(t); k < T; k++) q /= f[k]; return q; });
    };
    const all = [...Array(J).keys()];
    const ph = pooled ? pHat(all) : null;
    const e = all.map(j => { const pj = pooled ? ph : pHat([j]);
      return [...Array(T)].map((_, t) => C[j][t][age(t) - 1] / (w * pj[t]) - m[j]); });
    for (let t = 0; t < T; t++) { mean1[t] += e[0][t] / N; mean2[t] += e[1][t] / N;
      for (let s = 0; s < T; s++) cov[t][s] += e[0][t] * e[1][s] / N; }
    // C^_12 from residuals of the CL ratios
    const r = [0, 1].map(j => { const mu = e[j].reduce((x, v, t) => x + a[t] * v, 0); return e[j].map(v => v - mu); });
    let num = 0; for (let t = 0; t < T; t++) num += r[0][t] * r[1][t];
    const saa = a.reduce((x, v) => x + v * v, 0);
    const ch = num / (T - 2 + T * saa); sumC += ch; sumC2 += ch * ch;
  }
  for (let t = 0; t < T; t++) for (let s = 0; s < T; s++) cov[t][s] -= mean1[t] * mean2[s];
  const mean = sumC / N, se = Math.sqrt((sumC2 / N - mean * mean) / N);
  const noiseNew = s2 / (w * p(T - 1));
  console.log(`\n${name}: J = ${J}, T = ${T}, w = ${w}, s2 = ${s2}, m = ${m.slice(0, 2).join(', ')}, ${pooled ? 'pooled' : 'per-cohort'} pattern, weights ${wts}`);
  if (pooled) {
    console.log('  Cov(e_1t, e_2s), newest years (rows t, columns s): simulated / first order m1 m2 Gamma');
    const last = [...Array(Math.min(3, T)).keys()].map(i => T - Math.min(3, T) + i);
    for (const t of last) console.log('   ' + last.map(s =>
      `${(cov[t][s] * 1e4).toFixed(2)}/${(m[0] * m[1] * G[t][s] * 1e4).toFixed(2)}`).join('  ') + '   (x1e-4)');
    console.log(`  newest year: pattern shock m^2 Gamma_TT = ${(m[0] * m[1] * G[T - 1][T - 1] * 1e4).toFixed(2)}e-4 vs own noise s2/(w p) = ${(noiseNew * 1e4).toFixed(2)}e-4`);
  } else console.log(`  Cov(e_1T, e_2T) simulated ${(cov[T - 1][T - 1] * 1e4).toFixed(2)}e-4 (first order 0)`);
  console.log(`  E C^_12 (true C = 0): simulated ${(mean * 1e4).toFixed(3)} ± ${(se * 1e4).toFixed(3)} e-4, first order ${(pred * 1e4).toFixed(3)}e-4`);
}

const paid = [.08, .2, .32, .45, .58, .7, .8, .88, .95, 1];
const inc = [.3, .55, .7, .8, .87, .92, .95, .97, .99, 1];
const two = [.4, 1];
console.log(`S143, ${N} draws`);
run({ name: 'two ages, T = 2', Y: two, J: 2, m: [0.7, 0.7], w: 1000, s2: 1, pooled: true, wts: 'equal' });
run({ name: 'paid 10 years', Y: paid, J: 2, m: [0.7, 0.7], w: 1000, s2: 1, pooled: true, wts: 'equal' });
run({ name: 'paid 10 years', Y: paid, J: 2, m: [0.7, 0.7], w: 1000, s2: 1, pooled: true, wts: 'wp' });
run({ name: 'paid 10 years', Y: paid, J: 2, m: [0.6, 0.8], w: 1000, s2: 1, pooled: true, wts: 'equal' });
run({ name: 'incurred 10 years', Y: inc, J: 2, m: [0.7, 0.7], w: 1000, s2: 1, pooled: true, wts: 'equal' });
run({ name: 'paid 10 years', Y: paid, J: 10, m: Array(10).fill(0.7), w: 1000, s2: 1, pooled: true, wts: 'equal' });
run({ name: 'paid 10 years', Y: paid, J: 2, m: [0.7, 0.7], w: 1000, s2: 1, pooled: false, wts: 'equal' });
