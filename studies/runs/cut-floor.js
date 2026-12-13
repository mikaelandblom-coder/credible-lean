// S155: the floor of a data-chosen cut (Finding 99, `CutCurse.lean`; exploration, review lead L1).
// n cohorts with volumes w_j (equal, or lognormal with sd 1.5), estimates x_j = mu_j + eps_j / sqrt(w_j), eps of variance 1
// (normal, Laplace, or centred chi-square(1)/sqrt 2: skewed). Null world: all mu_j equal; clustered world: two halves 3
// noise units apart. The best two-group cut of the sorted estimates has gain B* (between-group sum of squares);
// checked: B* >= (sum w|x - xbar|)^2 / W in every draw (the pathwise floor, `sq_sum_abs_le_cutGain`).
// Reported: E B*, E floor, E T (total sum of squares), share B*/T, and the hierarchical group credibility
// Z_G = W_g t/(W_g t + 1), t = max(0, (B* - 1)/(W - sum W_g^2/W)) (ANOVA estimate of the group variance) at the null.
// A cut fixed in advance has E B = 1 at the null (one degree of freedom). Run: node studies/runs/cut-floor.js [R=5000]
'use strict';
const R = +(process.argv[2] || 5000);
// mulberry32 (32-bit integer arithmetic; the earlier float LCG multiplied past 2^53 and cycled)
let seed = 155;
function rand() {
  seed = (seed + 0x6D2B79F5) | 0; let t = seed;
  t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return (((t ^ (t >>> 14)) >>> 0) + 0.5) / 4294967296;
}
function rn() { return Math.sqrt(-2 * Math.log(rand())) * Math.cos(2 * Math.PI * rand()); }
function noise(kind) {
  if (kind === 'normal') return rn();
  if (kind === 'laplace') { const u = rand() - 0.5; return -Math.sign(u) * Math.log(1 - 2 * Math.abs(u)) / Math.SQRT2; }
  const z = rn(); return (z * z - 1) / Math.SQRT2;
}
function run(n, kind, unequal, gap) {
  let sB = 0, sF = 0, sT = 0, sZ = 0, viol = 0;
  for (let r = 0; r < R; r++) {
    const w = [], x = [];
    for (let j = 0; j < n; j++) {
      const wj = unequal ? Math.exp(1.5 * rn()) : 1;
      w.push(wj); x.push((j < n / 2 ? 0 : gap) + noise(kind) / Math.sqrt(wj));
    }
    const W = w.reduce((a, b) => a + b, 0), m = x.reduce((a, xj, j) => a + w[j] * xj, 0) / W;
    const idx = [...Array(n).keys()].sort((a, b) => x[a] - x[b]);
    let best = 0, bw = 0, cw = 0, cs = 0;
    for (let k = 0; k < n - 1; k++) {
      const j = idx[k]; cw += w[j]; cs += w[j] * (x[j] - m);
      const B = cs * cs / cw + cs * cs / (W - cw);
      if (B > best) { best = B; bw = cw; }
    }
    const T = x.reduce((a, xj, j) => a + w[j] * (xj - m) ** 2, 0);
    const F = x.reduce((a, xj, j) => a + w[j] * Math.abs(xj - m), 0) ** 2 / W;
    if (best < F - 1e-9) viol++;
    const t = Math.max(0, (best - 1) / (W - (bw * bw + (W - bw) ** 2) / W));
    sZ += (bw * bw * t / (bw * t + 1) + (W - bw) ** 2 * t / ((W - bw) * t + 1)) / W;
    sB += best; sF += F; sT += T;
  }
  console.log([kind.padEnd(7), unequal ? 'unequal' : 'equal  ', gap ? 'clusters' : 'null    ', String(n).padStart(3),
    (sB / R).toFixed(2).padStart(7), (sF / R).toFixed(2).padStart(7), (sT / R).toFixed(2).padStart(7),
    (sB / sT).toFixed(3), (sZ / R).toFixed(3), viol].join('  '));
}
console.log(`S155, R = ${R}. Columns: noise, volumes, world, n, E B*, E floor, E T, B*/T, mean Z_G, floor violations`);
for (const kind of ['normal', 'laplace', 'skewed'])
  for (const u of [false, true])
    for (const n of [5, 10, 20, 50, 100]) run(n, kind, u, 0);
for (const n of [10, 20, 100]) run(n, 'normal', false, 3);
