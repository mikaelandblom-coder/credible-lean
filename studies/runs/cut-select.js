// S157: fitted rules that choose between Bühlmann–Straub and a data-chosen two-group cut (Finding 100 open item;
// exploration, review lead L1 step 3; after Finding 99, S155, S156). Same worlds as S156 (soft-vs-cut.js).
// n cohorts, equal volumes, x_j = mu_j + eps_j, noise variance sigma² = 1 known (the unit). Two years of half volume:
// x = (x1 + x2)/2, x_t = mu + sqrt(2)·eps_t, so x has the same law as in S156 (other random stream).
// Loss: mean over cohorts of (prediction - mu_j)², noise units.
// Rules (no hand-set statistical number; B, grid sizes are computational):
//   BS, best, hier   as in S156 (BS shrinks to the mean; best = group means of the best cut; hier = hierarchical blend
//                    on the best cut with S155's ANOVA Ẑ_G and the pooled within Ẑ_w).
//   EH    (a) Engelman–Hartigan: share r = B*/T of the best cut against its null law (n iid normals: exact under normal
//         levels and noise at every Z, since the share is scale-free); hier if r > null 95% quantile, else BS.
//         The 5% level is the one conventional number in this file.
//   hierD (b) selection-adjusted hierarchical blend: the cut's degrees of freedom df = Σ cov(g_j, x_j)/σ² by parametric
//         bootstrap (Efron 2004 covariance penalty), x* = c + σε*, centre c = x̄ + √Ẑ(x - x̄) whose spread matches
//         the fitted level variance (Louis 1984 constrained Bayes; centre x itself doubles the spread, tried: CP then
//         picks hier at the null), then Ẑ_G = max(0, 1 - σ²(df - 1)/B*) and
//         Ẑ_w = max(0, 1 - σ²(n - df)/W) (W the within sum of squares), from E B* = signal + σ²(df - 1) and
//         E W = signal_w + σ²(n - df) (pathwise B* = Σ g_j(x_j - x̄); Finding 100 update), Jewell's form β_G + Ẑ_w(x - β_G),
//         β_G = x̄ + Ẑ_G(x̄_G - x̄). With fixed groups (df = 2) this is ANOVA; with a data-chosen cut df ≈ (2/π)(n - 1) at the null.
//   CP    (b') covariance-penalty choice among BS, best, hier, hierD: risk estimate Σ(x - p)²/n - σ² + 2σ² df/n,
//         df from the same bootstrap (hierD's inner df held at the outer estimate).
//   HO    (c) held-out year (CrossFit.integral_heldOutScore): fit each of BS, best, hier, hierD on one year (noise 2σ²),
//         score on the other, both folds; apply the winner to x.
//   NPEB  reference from the literature, normal-noise layer: Kiefer–Wolfowitz NPMLE of the level law on a grid (EM,
//         Jiang & Zhang 2009), prediction = its posterior mean. Not linear, needs the noise law.
//   min2, min3  oracles min(BS, best), min(BS, best, hier) per world (references, not rules).
// Run: node studies/runs/cut-select.js [R=2000] [B=40]
'use strict';
const R = +(process.argv[2] || 2000), BOOT = +(process.argv[3] || 40);
// mulberry32 (32-bit integer arithmetic; the earlier float LCG multiplied past 2^53 and cycled)
let seed = 157;
function rand() {
  seed = (seed + 0x6D2B79F5) | 0; let t = seed;
  t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return (((t ^ (t >>> 14)) >>> 0) + 0.5) / 4294967296;
}
function rn() { return Math.sqrt(-2 * Math.log(rand())) * Math.cos(2 * Math.PI * rand()); }
const mean = a => a.reduce((s, v) => s + v, 0) / a.length;

// Best two-group cut of the sorted estimates: k (size of lower group), B*, T, labels, group means.
function bestCut(x) {
  const n = x.length, m = mean(x), idx = [...Array(n).keys()].sort((a, b) => x[a] - x[b]);
  let best = -1, bk = 1, cs = 0;
  for (let k = 1; k < n; k++) {
    cs += x[idx[k - 1]] - m;
    const Bk = cs * cs / k + cs * cs / (n - k);
    if (Bk > best) { best = Bk; bk = k; }
  }
  const lab = Array(n); idx.forEach((j, r) => lab[j] = r < bk ? 0 : 1);
  const sum = [0, 0]; x.forEach((v, j) => sum[lab[j]] += v);
  const gm = [sum[0] / bk, sum[1] / (n - bk)], size = [bk, n - bk];
  const T = x.reduce((s, v) => s + (v - m) ** 2, 0);
  return { m, B: best, T, W: T - best, lab, gm, size, g: x.map((_, j) => gm[lab[j]]) };
}
function bsPred(x, s2) {
  const n = x.length, m = mean(x), S2 = x.reduce((s, v) => s + (v - m) ** 2, 0) / (n - 1);
  const Z = Math.max(0, 1 - s2 / S2); return x.map(v => m + Z * (v - m));
}
function hierPred(x, c, s2) {
  const n = x.length, k = c.size[0];
  const t = Math.max(0, (c.B - s2) / (n - (k * k + (n - k) ** 2) / n));
  const Zw = Math.max(0, 1 - s2 / (c.W / (n - 2)));
  return x.map((v, j) => { const nG = c.size[c.lab[j]], ZG = nG * t / (nG * t + s2); return c.m + ZG * (c.g[j] - c.m) + Zw * (v - c.g[j]); });
}
function hierDPred(x, c, s2, df) {
  const n = x.length;
  const ZG = c.B > 0 ? Math.max(0, 1 - s2 * (df - 1) / c.B) : 0, Zw = c.W > 0 ? Math.max(0, 1 - s2 * (n - df) / c.W) : 0;
  return x.map((v, j) => { const beta = c.m + ZG * (c.g[j] - c.m); return beta + Zw * (v - beta); });
}
// Bootstrap degrees of freedom (centre x̄ + √Ẑ(x - x̄), Ẑ the BS credibility): df_k = Σ_j mean_b (p*_kj ε*_j) / σ², for g (cut), BS, best (= g), hier, hierD.
function bootDf(x, s2, dfIn) {
  const n = x.length, sd = Math.sqrt(s2), acc = [0, 0, 0, 0], m = mean(x);
  const Z = Math.max(0, 1 - s2 * (n - 1) / x.reduce((s, v) => s + (v - m) ** 2, 0)), r = Math.sqrt(Z);
  const ctr = x.map(v => m + r * (v - m)); // moment-matched centre (Louis 1984): its spread estimates the level variance
  for (let b = 0; b < BOOT; b++) {
    const e = x.map(() => sd * rn()), xs = ctr.map((v, j) => v + e[j]), c = bestCut(xs);
    const ps = [c.g, bsPred(xs, s2), hierPred(xs, c, s2), dfIn === undefined ? c.g : hierDPred(xs, c, s2, dfIn)];
    ps.forEach((p, k) => { for (let j = 0; j < n; j++) acc[k] += p[j] * e[j]; });
  }
  return acc.map(a => a / BOOT / s2); // [cut, BS, hier, hierD]
}
// Fitted predictions of BS, best, hier, hierD on data x with noise variance s2.
function rules(x, s2) {
  const c = bestCut(x), df0 = bootDf(x, s2)[0];
  const preds = [bsPred(x, s2), c.g, hierPred(x, c, s2), hierDPred(x, c, s2, df0)];
  return { c, preds, df0 };
}
let nullR = {};
function nullShare(n) {
  if (nullR[n]) return nullR[n];
  const M = 20000, r = [];
  for (let i = 0; i < M; i++) { const c = bestCut(Array.from({ length: n }, rn)); r.push(c.B / c.T); }
  r.sort((a, b) => a - b);
  return nullR[n] = { mean: mean(r), q95: r[Math.floor(0.95 * M)] };
}
function npeb(x, s2) {
  const n = x.length, K = 40, it = 100, lo = Math.min(...x), hi = Math.max(...x);
  const u = Array.from({ length: K }, (_, k) => lo + (hi - lo) * k / (K - 1));
  const L = x.map(v => u.map(a => Math.exp(-((v - a) ** 2) / (2 * s2))));
  let w = Array(K).fill(1 / K);
  const f = Array(n);
  for (let t = 0; t < it; t++) {
    for (let j = 0; j < n; j++) { let s = 0; for (let k = 0; k < K; k++) s += w[k] * L[j][k]; f[j] = s; }
    const nw = Array(K).fill(0);
    for (let j = 0; j < n; j++) for (let k = 0; k < K; k++) nw[k] += L[j][k] / f[j];
    w = w.map((v, k) => v * nw[k] / n);
  }
  return x.map((_, j) => { let s = 0, num = 0; for (let k = 0; k < K; k++) { const q = w[k] * L[j][k]; s += q; num += q * u[k]; } return num / s; });
}

function replicate(mu) {
  const n = mu.length, x1 = mu.map(v => v + Math.SQRT2 * rn()), x2 = mu.map(v => v + Math.SQRT2 * rn());
  const x = x1.map((v, j) => (v + x2[j]) / 2), s2 = 1;
  const loss = p => p.reduce((s, v, j) => s + (v - mu[j]) ** 2, 0) / n;
  const { c, preds, df0 } = rules(x, s2);
  const L4 = preds.map(loss); // BS, best, hier, hierD
  // (a) Engelman–Hartigan
  const ns = nullShare(n), groups = c.B / c.T > ns.q95, eh = groups ? L4[2] : L4[0];
  // (b') covariance penalty among the four
  const df = bootDf(x, s2, df0);
  const dfs = [df[1], df[0], df[2], df[3]];
  const cp = preds.map((p, k) => p.reduce((s, v, j) => s + (x[j] - v) ** 2, 0) / n - s2 + 2 * s2 * dfs[k] / n);
  const kc = cp.indexOf(Math.min(...cp));
  // (c) held-out year, both folds
  const f1 = rules(x1, 2), f2 = rules(x2, 2), ho = [0, 1, 2, 3].map(k =>
    f1.preds[k].reduce((s, v, j) => s + (v - x2[j]) ** 2, 0) + f2.preds[k].reduce((s, v, j) => s + (v - x1[j]) ** 2, 0));
  const kh = ho.indexOf(Math.min(...ho));
  const ne = loss(npeb(x, s2));
  return { L: [...L4, eh, L4[kc], L4[kh], ne, Math.min(L4[0], L4[1]), Math.min(L4[0], L4[1], L4[2])],
    groups: groups ? 1 : 0, df0, kc, kh };
}

const NAMES = ['BS', 'best', 'hier', 'hierD', 'EH', 'CP', 'HO', 'NPEB', 'min2', 'min3'];
function world(label, n, draw) {
  const s = Array(NAMES.length).fill(0); let g = 0, df = 0; const ck = [0, 0, 0, 0], hk = [0, 0, 0, 0];
  for (let r = 0; r < R; r++) {
    const o = replicate(draw(n));
    o.L.forEach((v, i) => s[i] += v / R); g += o.groups / R; df += o.df0 / R; ck[o.kc]++; hk[o.kh]++;
  }
  const pct = a => a.map(v => Math.round(100 * v / R)).join('/');
  console.log([label.padEnd(24), String(n).padStart(3), ...s.map(v => v.toFixed(3).padStart(6)),
    (100 * g).toFixed(0).padStart(4), df.toFixed(1).padStart(5), pct(ck).padStart(12), pct(hk).padStart(12)].join(' '));
}

console.log(`S157, R = ${R}, B = ${BOOT}. Mean loss per cohort (noise units).`);
for (const n of [20, 100]) { const ns = nullShare(n); console.log(`null share n = ${n}: mean ${ns.mean.toFixed(4)}, 95% ${ns.q95.toFixed(4)} (2/π = ${(2 / Math.PI).toFixed(4)})`); }
console.log(['world'.padEnd(24), '  n', ...NAMES.map(v => v.padStart(6)), 'EH%g', ' dfC', ' CP% B/b/h/D', ' HO% B/b/h/D'].join(' '));
for (const n of [20, 100]) {
  for (const tau2 of [0, 0.25, 1, 4, 9])
    world(`normal tau2=${tau2}`, n, k => Array.from({ length: k }, () => Math.sqrt(tau2) * rn()));
  for (const tw of [0, 1])
    for (const gap of [1, 2, 3, 4, 6, 10])
      world(`clusters gap=${gap} tw=${tw}`, n,
        k => Array.from({ length: k }, (_, j) => (j < k / 2 ? -gap / 2 : gap / 2) + Math.sqrt(tw) * rn()));
}
