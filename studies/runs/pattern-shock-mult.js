// S151: exact first-order cross-cohort covariance of pooled-pattern chain-ladder loss ratios,
// additive vs multiplicative noise (Finding 91 (i), caveat; S150's control).
// Cohorts j = 0..J-1, accident years t = 0 (oldest) .. T-1, ages a_t = T - t, positions k = 0..T-1.
// The pattern f^_k (link k-1 -> k) is pooled over all cohorts and all rows with a_t > k.
//   additive (Finding 89, S143): C_k = C_{k-1} + X_k, X_k ~ N(w m y_k, w s2 y_k), independent;
//   multiplicative (S150, tau = 0): C_k = C_{k-1} e^xi, xi ~ N(theta_k, sig_k^2), E[C_k | C_{k-1}] = f_k C_{k-1}.
// Prediction: Cov(mu^_it, mu^_js) = m^2 Gamma_ts (i != j) with
//   additive        Gamma_ts = v_{older of t,s}  (F91 (i): Cov(N_k, C_latest) = 0)
//   chain-ladder    Gamma_ts = v_{newer of t,s}  (Cov(N_k, C_{s,latest}) = prod f * E Var(C_k | C_{k-1}) > 0)
// with v_t = sum over the links k not yet seen by year t of Var(f^_k)/f_k^2.
// The prediction error mu^ - L keeps Gamma_older in both worlds (the extra term is shared with the truth L).
// Equal-weight shock fit: E C^_12 = m^2 (tr Gamma - 1'Gamma 1/T) / (T - 1).
// Run: node studies/runs/pattern-shock-mult.js [draws]
'use strict';
const N = +(process.argv[2] || 20000);
let seed = 20261209;
function rnd() {
  seed = (seed + 0x6D2B79F5) | 0; let t = seed;
  t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}
function gauss() { let u = 0; while (u === 0) u = rnd(); return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * rnd()); }

function run({ name, Y, J = 2, m = 0.7, w = 1000, s2 = 1, noise }) {
  const T = Y.length, age = t => T - t, nk = k => T - k;
  const y = Y.map((v, k) => k ? v - Y[k - 1] : v);
  const sig2 = [s2 / (w * m * m * Y[0])];
  for (let k = 1; k < T; k++) sig2.push(s2 / (w * m * m) * (1 / Y[k - 1] - 1 / Y[k]));
  const th = sig2.map((v, k) => (k ? Math.log(Y[k] / Y[k - 1]) : Math.log(w * m * Y[0])) - v / 2);
  // v_k = Var(f^_k)/f_k^2 to first order in 1/D
  const Ecum = [1]; for (let k = 1; k < T; k++) Ecum.push(Ecum[k - 1] * Math.exp(sig2[k - 1]));  // E C_{k-1}^2/(E C_{k-1})^2
  const vk = k => noise === 'add' ? sig2[k] / (J * nk(k)) : (Math.exp(sig2[k]) - 1) * Ecum[k] / (J * nk(k));
  const v = [...Array(T)].map((_, t) => { let s = 0; for (let k = age(t); k < T; k++) s += vk(k); return s; });
  const G = { older: (t, u) => v[Math.min(t, u)], newer: (t, u) => v[Math.max(t, u)] };
  const Chat = g => { let tr = 0, tot = 0; for (let t = 0; t < T; t++) { tr += g(t, t); for (let u = 0; u < T; u++) tot += g(t, u); }
    return m * m * (tr - tot / T) / (T - 1); };
  // simulate
  const Ex = [...Array(T)].map(() => new Array(T).fill(0)), e0 = new Array(T).fill(0), e1 = new Array(T).fill(0);
  const Mx = [...Array(T)].map(() => new Array(T).fill(0)), m0 = new Array(T).fill(0), m1 = new Array(T).fill(0);
  let sC = 0, sC2 = 0;
  for (let d = 0; d < N; d++) {
    const C = [];
    for (let j = 0; j < J; j++) { C.push([]); for (let t = 0; t < T; t++) {
      const row = []; let c = 0, lc = 0;
      for (let k = 0; k < T; k++) {
        if (noise === 'add') c += w * m * y[k] + Math.sqrt(w * s2 * y[k]) * gauss();
        else { lc += th[k] + Math.sqrt(sig2[k]) * gauss(); c = Math.exp(lc); }
        row.push(c); }
      C[j].push(row); } }
    const f = new Array(T).fill(1);
    for (let k = 1; k < T; k++) { let nu = 0, de = 0;
      for (let j = 0; j < J; j++) for (let t = 0; t < T; t++) if (age(t) > k) { nu += C[j][t][k]; de += C[j][t][k - 1]; }
      f[k] = nu / de; }
    const ip = [...Array(T)].map((_, t) => { let q = 1; for (let k = age(t); k < T; k++) q *= f[k]; return q; });  // 1/p^_t
    const mu = [0, 1].map(j => [...Array(T)].map((_, t) => C[j][t][age(t) - 1] * ip[t] / w));
    const er = [0, 1].map(j => mu[j].map((x, t) => x - C[j][t][T - 1] / w));   // prediction error mu^ - L
    for (let t = 0; t < T; t++) { e0[t] += er[0][t]; e1[t] += er[1][t]; for (let u = 0; u < T; u++) Ex[t][u] += er[0][t] * er[1][u]; }
    for (let t = 0; t < T; t++) { m0[t] += mu[0][t]; m1[t] += mu[1][t]; for (let u = 0; u < T; u++) Mx[t][u] += mu[0][t] * mu[1][u]; }
    const mb = mu.map(r => r.reduce((a, b) => a + b, 0) / T);
    let num = 0; for (let t = 0; t < T; t++) num += (mu[0][t] - mb[0]) * (mu[1][t] - mb[1]);
    const c12 = num / (T - 1); sC += c12; sC2 += c12 * c12;
  }
  const cov = (t, u) => Mx[t][u] / N - (m0[t] / N) * (m1[u] / N);
  const fmt = x => (x * 1e4).toFixed(2);
  console.log(`\n${name}, ${noise === 'add' ? 'additive' : 'multiplicative (lognormal)'} noise, J = ${J}, T = ${T}, pooled pattern`);
  // rows: newest year t = T-1 against each older year u; and the full-matrix summaries
  const show = [...new Set([0, Math.floor(T / 2), T - 2])].filter(u => u < T - 1);
  console.log('  Cov(mu^_0,newest, mu^_1,u) x1e-4, u = ' + show.join(', ') + ' (sim / Gamma older / Gamma newer):');
  console.log('    ' + show.map(u => `${fmt(cov(T - 1, u))} / ${fmt(m * m * G.older(T - 1, u))} / ${fmt(m * m * G.newer(T - 1, u))}`).join('   '));
  console.log('  same (older year of cohort 0, newest of cohort 1): ' +
    show.map(u => `${fmt(cov(u, T - 1))}`).join('   '));
  let off = 0, po = 0, pn = 0, dg = 0, pd = 0, eo = 0, en = 0;
  for (let t = 0; t < T; t++) for (let u = 0; u < T; u++) {
    const c = cov(t, u), a = m * m * G.older(t, u), b = m * m * G.newer(t, u);
    if (t === u) { dg += c; pd += a; } else { off += c; po += a; pn += b; eo += Math.abs(c - a); en += Math.abs(c - b); } }
  const no = T * T - T;
  console.log(`  diagonal mean ${fmt(dg / T)} (first order ${fmt(pd / T)}); off-diagonal mean ${fmt(off / no)} (older ${fmt(po / no)}, newer ${fmt(pn / no)});` +
    ` mean |sim - pred| off-diagonal: older ${fmt(eo / no)}, newer ${fmt(en / no)}`);
  { const ecov = (t, u) => Ex[t][u] / N - (e0[t] / N) * (e1[u] / N); let eo2 = 0, ea = 0, eb = 0;
    for (let t = 0; t < T; t++) for (let u = 0; u < T; u++) if (t !== u) { eo2 += ecov(t, u); ea += Math.abs(ecov(t, u) - m * m * G.older(t, u)); eb += Math.abs(ecov(t, u) - m * m * G.newer(t, u)); }
    console.log(`  prediction error mu^ - L, off-diagonal mean ${fmt(eo2 / no)} (older ${fmt(po / no)}, newer ${fmt(pn / no)}); mean |sim - pred|: older ${fmt(ea / no)}, newer ${fmt(eb / no)}`); }
  const mC = sC / N, se = Math.sqrt((sC2 / N - mC * mC) / N);
  console.log(`  E C^_12 = ${fmt(mC)} ± ${fmt(se)} (Gamma older ${fmt(Chat(G.older))}, Gamma newer ${fmt(Chat(G.newer))})`);
}

const paid = [.08, .2, .32, .45, .58, .7, .8, .88, .95, 1];
const inc = [.3, .55, .7, .8, .87, .92, .95, .97, .99, 1];
console.log(`S151, ${N} draws; S143/S150 patterns, m = 0.7, w = 1000, s2 = 1; covariances x1e-4`);
for (const noise of ['add', 'mult']) {
  run({ name: 'paid', Y: paid, noise });
  run({ name: 'incurred', Y: inc, noise });
  run({ name: 'two ages (p = 0.4)', Y: [.4, 1], noise });
}
run({ name: 'paid', Y: paid, J: 4, noise: 'mult' });
