// S156: soft membership against a data-chosen hard cut (Finding 100; exploration, review lead L1 step 2; after Finding 99, S155).
// n cohorts, equal volumes, estimates x_j = mu_j + eps_j, eps ~ N(0, 1) (noise variance known, = 1: the unit).
// Worlds: (a) normal levels mu ~ N(0, tau2) (Z = tau2/(tau2 + 1)); (b) two clusters at -/+ gap/2 (halves), with
// normal within-cluster spread tau2w. Loss: mean over cohorts of (prediction - mu_j)^2, in noise units.
// Estimators (all fitted, no hand-set numbers):
//   BS    x̄ + Ẑ(x_j - x̄), Ẑ = max(0, 1 - 1/S²), S² the sample variance (Bühlmann–Straub, sigma² known).
//   cut   group mean of the median cut (two halves of the sorted estimates).
//   best  group mean of the best cut (max between-group sum of squares, as in S155).
//   hier  hierarchical blend on the best cut: x̄ + Ẑ_G(x̄_G - x̄) + Ẑ_w(x_j - x̄_G), Ẑ_G as in S155 (ANOVA group variance
//         t = max(0, (B* - 1)/(n - Σn_G²/n)), Ẑ_G = n_G t/(n_G t + 1)), Ẑ_w = max(0, 1 - 1/S_w²), S_w² the pooled
//         within-group variance (n - 2 degrees of freedom). The fit treats the data-chosen groups as given.
//   hierF hier in Jewell's form (prediction β_G + Ẑ_w(x_j - β_G), β_G = x̄ + Ẑ_G(x̄_G - x̄)) with B* - 1 replaced by
//         B* - (2/π)(n - 1)²/n, Finding 99's null floor (normal noise): a floor-corrected group credibility.
//   min   the smaller of BS and best per world (an oracle that knows which rule wins; a reference, not a rule).
// Large-n theory for (a) (Finding 100): BS -> Z; median cut -> Z + s²[(Z - 2/π)² + 2/π - 4/π²], s² = 1/(1 - Z);
// hier -> Z + s²[(2/π)(a² - 2ab) + b²], a = 1 - Z_w, b = Z - Z_w, Z_w = max(0, 1 - 1/(s²(1 - 2/π))).
// Run: node studies/runs/soft-vs-cut.js [R=4000]
'use strict';
const R = +(process.argv[2] || 4000);
// mulberry32 (32-bit integer arithmetic; the earlier float LCG multiplied past 2^53 and cycled)
let seed = 156;
function rand() {
  seed = (seed + 0x6D2B79F5) | 0; let t = seed;
  t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return (((t ^ (t >>> 14)) >>> 0) + 0.5) / 4294967296;
}
function rn() { return Math.sqrt(-2 * Math.log(rand())) * Math.cos(2 * Math.PI * rand()); }
const mean = a => a.reduce((s, v) => s + v, 0) / a.length;

function fit(x, mu) {
  const n = x.length, m = mean(x);
  const S2 = x.reduce((s, v) => s + (v - m) ** 2, 0) / (n - 1);
  const Z = Math.max(0, 1 - 1 / S2);
  const loss = p => p.reduce((s, v, j) => s + (v - mu[j]) ** 2, 0) / n;
  const bs = x.map(v => m + Z * (v - m));
  const idx = [...Array(n).keys()].sort((a, b) => x[a] - x[b]);
  const groupPred = k => { // first k sorted in group A
    const A = idx.slice(0, k), B = idx.slice(k), gA = mean(A.map(j => x[j])), gB = mean(B.map(j => x[j]));
    const g = Array(n); A.forEach(j => g[j] = gA); B.forEach(j => g[j] = gB); return g;
  };
  const med = groupPred(Math.floor(n / 2));
  let best = -1, bk = 1, cs = 0;
  for (let k = 1; k < n; k++) {
    cs += x[idx[k - 1]] - m;
    const Bk = cs * cs / k + cs * cs / (n - k);
    if (Bk > best) { best = Bk; bk = k; }
  }
  const g = groupPred(bk);
  const t = Math.max(0, (best - 1) / (n - (bk * bk + (n - bk) ** 2) / n));
  const Sw2 = x.reduce((s, v, j) => s + (v - g[j]) ** 2, 0) / (n - 2);
  const Zw = Math.max(0, 1 - 1 / Sw2);
  const hier = x.map((v, j) => {
    const nG = idx.indexOf(j) < bk ? bk : n - bk, ZG = nG * t / (nG * t + 1);
    return m + ZG * (g[j] - m) + Zw * (v - g[j]);
  });
  // hierF: Jewell's form with the group gain corrected by Finding 99's null floor F0 = (2/π)(n - 1)²/n (normal noise):
  // t' = max(0, (B* - F0)/(n - Σn_G²/n)), β_G = x̄ + Ẑ'_G(x̄_G - x̄), prediction β_G + Ẑ_w(x_j - β_G).
  const F0 = (2 / Math.PI) * (n - 1) ** 2 / n;
  const tF = Math.max(0, (best - F0) / (n - (bk * bk + (n - bk) ** 2) / n));
  const hierF = x.map((v, j) => {
    const nG = idx.indexOf(j) < bk ? bk : n - bk, ZG = nG * tF / (nG * tF + 1), beta = m + ZG * (g[j] - m);
    return beta + Zw * (v - beta);
  });
  return [loss(bs), loss(med), loss(g), loss(hier), loss(hierF)];
}

function world(label, n, draw) {
  const s = [0, 0, 0, 0, 0];
  for (let r = 0; r < R; r++) {
    const mu = draw(n), x = mu.map(v => v + rn());
    fit(x, mu).forEach((v, i) => s[i] += v / R);
  }
  const out = [label.padEnd(26), String(n).padStart(3), ...s.map(v => v.toFixed(3).padStart(7)),
    Math.min(s[0], s[2]).toFixed(3).padStart(7)];
  console.log(out.join('  '));
}

function theory(Z) {
  const s2 = 1 / (1 - Z), c = 2 / Math.PI;
  const cut = Z + s2 * ((Z - c) ** 2 + c - c * c);
  const Zw = Math.max(0, 1 - 1 / (s2 * (1 - c))), a = 1 - Zw, b = Z - Zw;
  const hier = Z + s2 * (c * (a * a - 2 * a * b) + b * b);
  return [Z, cut, hier];
}

console.log(`S156, R = ${R}. Mean loss per cohort (noise units). Columns: world, n, BS, median cut, best cut, hier, hierF, min(BS, best)`);
console.log('Large-n theory, normal levels: Z, BS, median cut, hier');
for (const tau2 of [0, 0.25, 1, 4, 9, 99]) {
  const Z = tau2 / (tau2 + 1); console.log('  ' + [Z, ...theory(Z)].map(v => v.toFixed(3)).join('  '));
}
for (const n of [20, 100]) {
  for (const tau2 of [0, 0.25, 1, 4, 9])
    world(`normal tau2=${tau2}`, n, k => Array.from({ length: k }, () => Math.sqrt(tau2) * rn()));
  for (const tw of [0, 1])
    for (const gap of [1, 2, 3, 4, 6, 10])
      world(`clusters gap=${gap} tau2w=${tw}`, n,
        k => Array.from({ length: k }, (_, j) => (j < k / 2 ? -gap / 2 : gap / 2) + Math.sqrt(tw) * rn()));
}
