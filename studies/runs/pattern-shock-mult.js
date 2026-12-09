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
// Run: node studies/runs/pattern-shock-mult.js [draws]          (S151)
//      node studies/runs/pattern-shock-mult.js [draws] next     (S152, next-year target; below)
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

// S152 (Finding 91 (vi)): the stated MSE of a pricing rule c (sum c = 1) on the cohort means X_j = sum_t a_t mu^_jt,
// target a NEXT accident year of cohort k (independent of the data given the level). Same draws with the true
// pattern give the known-pattern MSE; the pooled pattern's extra MSE is predicted (first order) as
//   m^2 (a'Gamma^add a + 2 B phi'c),  B = sum_{s older than t} a_t a_s (v_t - v_s),
// i.e. m^2 a'Gamma^CL a under the chain-ladder mean with phi = 1, m^2 a'Gamma^add a under additive increments (no B term),
// phi_j = row j's share of Var N_k over its share of E sum C_{k+1} (lognormal rows of size W_j: phi_j = W_j sum W / sum W^2).
// Decomposition: extra = Var(m a'(rho - 1)) [= m^2 a'Gamma^add a] + 2 Cov(m a'(rho - 1), c'X^known) [= 2 m^2 B phi'c, 0 additive].
function runNext({ name, Y, W, m = 0.7, s2 = 1, tau = 0.07, z = 0.5, noise }) {
  const T = Y.length, J = W.length, age = t => T - t, nk = k => T - k, w0 = 1000;
  const y = Y.map((v, k) => k ? v - Y[k - 1] : v);
  const sig2 = [s2 / (w0 * m * m * Y[0])];
  for (let k = 1; k < T; k++) sig2.push(s2 / (w0 * m * m) * (1 / Y[k - 1] - 1 / Y[k]));
  const thk = k => Math.log(Y[k] / Y[k - 1]) - sig2[k] / 2;
  const SW = W.reduce((a, b) => a + b, 0), SW2 = W.reduce((a, b) => a + b * b, 0);
  const Ecum = [1]; for (let k = 1; k < T; k++) Ecum.push(Ecum[k - 1] * Math.exp(sig2[k - 1]));
  // additive: Var f^_k / f_k^2 = s2 (1/Y_{k-1} - 1/Y_k) / (m^2 n_k sum W); lognormal (same CV per row): (e^sig2 - 1) Ecum sum W^2 / (n_k (sum W)^2)
  const vk = k => noise === 'add' ? s2 * (k ? 1 / Y[k - 1] - 1 / Y[k] : 1 / Y[0]) / (m * m * nk(k) * SW)
    : (Math.exp(sig2[k]) - 1) * Ecum[k] * SW2 / (nk(k) * SW * SW);
  const v = [...Array(T)].map((_, t) => { let s = 0; for (let k = age(t); k < T; k++) s += vk(k); return s; });
  const a = new Array(T).fill(1 / T);
  let gAdd = 0, B = 0;
  for (let t = 0; t < T; t++) for (let s = 0; s < T; s++) { gAdd += a[t] * a[s] * v[Math.min(t, s)]; if (s < t) B += a[t] * a[s] * (v[t] - v[s]); }
  const phi = W.map(x => noise === 'add' ? 1 : x * SW / SW2);
  const rules = [...Array(J)].map((_, k) => [...Array(J)].map((_, j) => (j === k ? z : 0) + (1 - z) / J));   // c for target cohort k
  const pred = rules.map(c => m * m * (gAdd + (noise === 'add' ? 0 : 2 * B * c.reduce((s, cj, j) => s + cj * phi[j], 0))));
  const sums = rules.map(() => ({ d: 0, d2: 0, var: 0, cross: 0, kn: 0 }));
  const cell = (th, wj, k, c, lc) => {   // one increment; returns [c, lc]
    if (noise === 'add') return [c + wj * th * y[k] + Math.sqrt(wj * s2 * y[k]) * gauss(), 0];
    const l = (k ? lc + thk(k) : Math.log(wj * th * Y[0]) - sig2[0] / 2) + Math.sqrt(sig2[k]) * gauss();
    return [Math.exp(l), l]; };
  for (let d = 0; d < N; d++) {
    const th = W.map(() => m + tau * gauss());
    const C = W.map((wj, j) => [...Array(T)].map(() => { const row = []; let c = 0, lc = 0;
      for (let k = 0; k < T; k++) { [c, lc] = cell(th[j], wj, k, c, lc); row.push(c); } return row; }));
    const f = new Array(T).fill(1);
    for (let k = 1; k < T; k++) { let nu = 0, de = 0;
      for (let j = 0; j < J; j++) for (let t = 0; t < T; t++) if (age(t) > k) { nu += C[j][t][k]; de += C[j][t][k - 1]; }
      f[k] = nu / de; }
    const ip = [...Array(T)].map((_, t) => { let q = 1; for (let k = age(t); k < T; k++) q *= f[k]; return q; });
    const Xp = W.map((wj, j) => a.reduce((s, at, t) => s + at * C[j][t][age(t) - 1] * ip[t] / wj, 0));
    const Xk = W.map((wj, j) => a.reduce((s, at, t) => s + at * C[j][t][age(t) - 1] / (wj * Y[age(t) - 1]), 0));
    rules.forEach((c, k) => {
      let yn = 0, lc = 0; for (let q = 0; q < T; q++) [yn, lc] = cell(th[k], W[k], q, yn, lc);   // next year's ultimate
      const tgt = yn / W[k];
      const pp = c.reduce((s, cj, j) => s + cj * Xp[j], 0), pk = c.reduce((s, cj, j) => s + cj * Xk[j], 0);
      const dlt = (pp - tgt) ** 2 - (pk - tgt) ** 2, D = pp - pk, S = sums[k];
      S.d += dlt; S.d2 += dlt * dlt; S.var += D * D; S.cross += 2 * D * (pk - m); S.kn += (pk - tgt) ** 2; });
  }
  const fmt = x => (x * 1e4).toFixed(2);
  console.log(`\n${name}, ${noise === 'add' ? 'additive' : 'lognormal'} noise, J = ${J}, sizes ${W.join('/')}, phi ${phi.map(x => x.toFixed(2)).join('/')}, tau = ${tau}, z = ${z}`);
  console.log(`  m^2 a'Gamma^add a ${fmt(m * m * gAdd)}, m^2 a'Gamma^CL a ${fmt(m * m * (gAdd + 2 * B))}, 2 m^2 B ${fmt(2 * m * m * B)}`);
  sums.forEach((S, k) => { const md = S.d / N, se = Math.sqrt((S.d2 / N - md * md) / N);
    console.log(`  target cohort ${k}: extra MSE ${fmt(md)} ± ${fmt(se)} (pred ${fmt(pred[k])}; Gamma^add alone ${fmt(m * m * gAdd)})` +
      `  = Var ${fmt(S.var / N)} + 2Cov ${fmt(S.cross / N)};  known-pattern MSE ${fmt(S.kn / N)}`); });
}

const paid = [.08, .2, .32, .45, .58, .7, .8, .88, .95, 1];
const inc = [.3, .55, .7, .8, .87, .92, .95, .97, .99, 1];
if (process.argv[3] === 'next') {
  console.log(`S152, ${N} draws; next-year target, rule c = z e_k + (1 - z) 1/J; covariances and MSEs x1e-4`);
  for (const noise of ['add', 'mult']) {
    run2({ name: 'paid', Y: paid, W: [1000, 1000], noise });
    run2({ name: 'two ages (p = 0.4)', Y: [.4, 1], W: [1000, 1000], noise });
  }
  run2({ name: 'incurred', Y: inc, W: [1000, 1000], noise: 'mult' });
  run2({ name: 'paid', Y: paid, W: [1000, 1000, 1000, 1000], noise: 'mult' });
  run2({ name: 'paid, unequal sizes', Y: paid, W: [500, 2500], noise: 'mult' });
  run2({ name: 'two ages, unequal sizes', Y: [.4, 1], W: [500, 2500], noise: 'mult' });
  process.exit(0);
}
function run2(o) { runNext(o); }
console.log(`S151, ${N} draws; S143/S150 patterns, m = 0.7, w = 1000, s2 = 1; covariances x1e-4`);
for (const noise of ['add', 'mult']) {
  run({ name: 'paid', Y: paid, noise });
  run({ name: 'incurred', Y: inc, noise });
  run({ name: 'two ages (p = 0.4)', Y: [.4, 1], noise });
}
run({ name: 'paid', Y: paid, J: 4, noise: 'mult' });
