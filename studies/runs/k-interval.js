// S271: the exact interval for k (Harville and Fenech 1985) on skewed claims with few cohorts, against E.kRange.
// Committed and first run as "S270" (6ee63e5), a number already taken; relabelled S271 and rerun, same code and seed.
//
// PROTOCOL, written and committed before the first run that shows results (2026-12-30).
//   Question (notes/simulation-claims.md row 4): (1) does the exact normal-theory interval for k = σ²/τ²
//     (studies/literature.md §10fj) keep its 95 % coverage when levels or claims are skewed and cohorts few;
//     (2) how does it compare with the bootstrap range E.kRange (percentile, resampled cohorts)?
//   Seen before writing it: a throwaway check of the exact interval in normal worlds only (95.0 to 95.3 % in four
//     settings); S225 (bootstrap with its own code: 81 to 92 % with normal levels, 77 to 88 % with exponential levels,
//     10 to 80 cohorts). Nothing of the exact interval on skewed data.
//   Interval: G(γ) = Σ (m_j − μ̂_γ)²/(γ + 1/w_j) / ((J−1) σ̂²), γ = 1/k, w_j the cohort's total volume, μ̂_γ the average in
//     weights 1/(γ + 1/w_j), σ̂² the pooled within variance on Σ(T_j − 1) degrees of freedom. The interval is all γ ≥ 0 with
//     G(γ) between the 2.5 and 97.5 % points of F(J−1, Σ(T_j−1)); G falls in γ, so the true k is inside iff G(1/k) is.
//     An empty set (G(0) below the lower point) is reported as k = ∞ and counts as a miss.
//   E.kRange: app/engine.js as committed, B = 1000 resamples.
//   Worlds: J = 5, 10, 20, 40, 160 cohorts, T = 5 years, volumes over a factor 30 on a log scale; the true k set so that
//     the median cohort has z = 0.2, 0.5 or 0.8. Eight laws:
//     additive noise with variance σ²/volume, the same at every level; levels normal or exponential (centred), noise
//       normal or gamma with shape 0.5·(volume / median volume), per year                                   (4 laws; NN is the control)
//     claims: X = sum of claims / expected sum, counts Poisson(0.1·volume·θ), claim size mean 1; (level θ, claim size):
//       (gamma cv 0.3, fixed), (gamma cv 0.3, lognormal sdlog 1.5), (gamma cv 0.3, Pareto α = 2.5),
//       (lognormal cv 1, lognormal sdlog 1.5). Noise variance grows with the level; k = E[Var]/Var θ.          (4 laws)
//     k is a property of the law and volumes, never fitted.
//   Replications: exact interval 20,000 per world (Monte Carlo se 0.15 points at 95 %). E.kRange on the first 4,000 of
//     the same draws, J ≤ 40 only (cost of the package function). Widths on the first 4,000 draws.
//     One seed, 2701, for data; one run.
//   PRIMARY score: share of replications whose interval contains the true k (nominal 95 %), and the shares missing with
//     the true k below and above it.
//   Secondary: width of the range for the median cohort's z (z at the lower k minus z at the upper k; in [0, 1]); share
//     with no upper end (k = ∞ allowed); share of empty exact sets.
//   Comparisons: exact − kRange coverage, paired on the same draws, ± 2 SE; width difference likewise, J ≤ 40.
//   Against the idea ("the exact interval can be quoted for claims"): coverage below 93 % by more than 2 SE in any
//     skewed world with J ≤ 20. Against "it is the better of the two": any world where kRange's coverage is nearer to
//     95 % beyond 2 SE.
//   Guess before the run (not proved): skewed levels or heavy claims give cohort means an excess kurtosis that does not
//     average out over cohorts, so the exact interval's coverage falls as J grows and does not return to 95 %.
//   Not covered: unequal numbers of years, noise variances differing between cohorts other than through the level, a
//     common year effect, trends.
//   Nothing is dropped; every world is printed.
// Run: node studies/runs/k-interval.js [--jobs=k]
'use strict';
const L = require('./lib.js'), { E } = L;
const SEED = 2701, R = 20000, RB = 4000, B = 1000, T = 5, P = console.log;

// ---------------------------------------------------------------- F quantiles (regularised incomplete beta)
function lgam(x) {
  const c = [76.18009172947146, -86.50532032941677, 24.01409824083091, -1.231739572450155, 0.001208650973866179, -0.000005395239384953];
  let y = x, s = 1.000000000190015; for (const a of c) s += a / ++y;
  const t = x + 5.5; return (x + 0.5) * Math.log(t) - t + Math.log(2.5066282746310005 * s / x);
}
function betacf(a, b, x) {
  let c = 1, d = 1 - (a + b) * x / (a + 1); d = 1 / d; let h = d;
  for (let m = 1; m <= 500; m++) {
    for (const aa of [m * (b - m) * x / ((a + 2 * m - 1) * (a + 2 * m)), -(a + m) * (a + b + m) * x / ((a + 2 * m) * (a + 2 * m + 1))]) {
      d = 1 + aa * d; d = 1 / d; c = 1 + aa / c; h *= d * c;
    }
    if (Math.abs(d * c - 1) < 1e-13) return h;
  }
  throw new Error('betacf');
}
function betai(a, b, x) {
  if (x <= 0 || x >= 1) return x <= 0 ? 0 : 1;
  const f = Math.exp(lgam(a + b) - lgam(a) - lgam(b) + a * Math.log(x) + b * Math.log(1 - x));
  return x < (a + 1) / (a + b + 2) ? f * betacf(a, b, x) / a : 1 - f * betacf(b, a, 1 - x) / b;
}
function fQuantile(p, d1, d2) {
  let lo = 0, hi = 1;
  for (let i = 0; i < 100; i++) { const x = (lo + hi) / 2; if (betai(d1 / 2, d2 / 2, x) < p) lo = x; else hi = x; }
  return d2 * lo / (d1 * (1 - lo));
}

// ---------------------------------------------------------------- worlds
const LAWS = [
  { name: 'levels normal, noise normal', level: 'normal', noise: 'normal' },
  { name: 'levels exponential, noise normal', level: 'exp', noise: 'normal' },
  { name: 'levels normal, noise gamma', level: 'normal', noise: 'gamma' },
  { name: 'levels exponential, noise gamma', level: 'exp', noise: 'gamma' },
  { name: 'claims: gamma cv 0.3, fixed size', theta: 'g03', sev: 'fixed' },
  { name: 'claims: gamma cv 0.3, lognormal size', theta: 'g03', sev: 'ln' },
  { name: 'claims: gamma cv 0.3, Pareto size', theta: 'g03', sev: 'par' },
  { name: 'claims: lognormal cv 1, lognormal size', theta: 'ln1', sev: 'ln' },
];
const LAMBDA = 0.1, EY2 = { fixed: 1, ln: Math.exp(2.25), par: 6 }, TAU2 = { g03: 0.09, ln1: 1 };
const SEV = { fixed: () => 1, ln: (r) => Math.exp(1.5 * r.normal() - 1.125), par: (r) => 1.5 * (Math.pow(1 - r(), -0.4) - 1) };
const THETA = { g03: (r) => r.gamma(1 / 0.09) * 0.09, ln1: (r) => Math.exp(Math.sqrt(Math.LN2) * r.normal() - Math.LN2 / 2) };

/** Volumes per year, the true k and a function drawing one data set. */
function world(p) {
  const law = LAWS[p.law], J = p.J, s = L.range(J).map((j) => Math.pow(30, j / (J - 1)));
  const sorted = [...s].sort((a, b) => a - b), med = (sorted[(J - 1) >> 1] + sorted[J >> 1]) / 2;
  const claims = !!law.theta;
  const Wmed = claims ? (EY2[law.sev] / LAMBDA / TAU2[law.theta]) * p.z / (1 - p.z) : med * T;
  const k = claims ? EY2[law.sev] / LAMBDA / TAU2[law.theta] : Wmed * (1 - p.z) / p.z;   // additive: τ² = 1, σ² = k
  const u = s.map((x) => (x / med) * Wmed / T), w = u.map((x) => L.range(T).map(() => x));
  const draw = (r) => ({ w, X: u.map((uj, j) => {
    if (claims) {
      const th = THETA[law.theta](r), sev = SEV[law.sev], m = LAMBDA * uj;
      return L.range(T).map(() => { let n = r.poisson(m * th), x = 0; while (n-- > 0) x += sev(r); return x / m; });
    }
    const th = law.level === 'normal' ? r.normal() : -Math.log(1 - r()) - 1, sd = Math.sqrt(k / uj), a = 0.5 * s[j] / med;
    return L.range(T).map(() => th + sd * (law.noise === 'normal' ? r.normal() : r.skewed(a)));
  }) });
  return { k, u, zmedW: Wmed, draw };
}

// ---------------------------------------------------------------- one world
function runWorld(p) {
  const { k, zmedW, draw } = world(p), J = p.J, r = E.rng(SEED + 1000 * p.i), rb = E.rng(SEED + 1000 * p.i + 500);
  const d1 = J - 1, d2 = J * (T - 1), fLo = fQuantile(0.025, d1, d2), fHi = fQuantile(0.975, d1, d2);
  const zAt = (kk) => (kk === Infinity ? 0 : zmedW / (zmedW + kk));
  const boot = J <= 40, ex = { in: 0, below: 0, above: 0, empty: 0, noUp: 0, bad: 0 }, bs = { in: 0, below: 0, above: 0, noUp: 0 };
  const dIn = [], dW = [], wEx = [], wBs = [];
  for (let n = 0; n < R; n++) {
    const data = draw(r), W = data.w.map(L.sum), m = data.X.map((x) => L.sum(x) / T);   // equal volumes within a cohort
    let ss = 0; for (let j = 0; j < J; j++) for (let t = 0; t < T; t++) ss += data.w[j][t] * (data.X[j][t] - m[j]) ** 2;
    const s2 = ss / d2;
    const G = (g) => {
      let a = 0, c = 0; for (let j = 0; j < J; j++) { const v = 1 / (g + 1 / W[j]); a += v; c += v * m[j]; }
      const mu = c / a; let q = 0; for (let j = 0; j < J; j++) q += (m[j] - mu) ** 2 / (g + 1 / W[j]);
      return q / (d1 * s2);
    };
    const gTrue = G(1 / k);
    let inEx = 0;
    if (!(s2 > 0)) ex.bad++;
    else if (G(0) < fLo) { ex.empty++; ex.below++; }                  // the set {γ ≥ 0} is empty: reported as k = ∞
    else if (gTrue > fHi) ex.above++;                                  // true γ below the set: true k above the interval
    else if (gTrue < fLo) ex.below++;                                  // true k below the interval
    else { ex.in++; inEx = 1; }
    if (n >= RB) continue;
    // the ends, for the width: γ solving G = f, 0 if G(0) ≤ f
    const root = (f) => {
      if (!(G(0) > f)) return 0;
      let hi = 1 / k; while (G(hi) > f && hi < 1e12) hi *= 4;
      let lo = 0; for (let i = 0; i < 50; i++) { const x = (lo + hi) / 2; if (G(x) > f) lo = x; else hi = x; }
      return (lo + hi) / 2;
    };
    const gL = root(fHi), gU = root(fLo), kHi = gL > 0 ? 1 / gL : Infinity, kLo = gU > 0 ? 1 / gU : Infinity;
    if (kHi === Infinity) ex.noUp++;
    wEx.push(zAt(kLo) - zAt(kHi));
    if (!boot) continue;
    const o = E.kRange(data, { B, seed: Math.floor(rb() * 2147483647) });
    const inBs = o.lo <= k && k <= o.hi ? 1 : 0;
    bs.in += inBs; bs.below += k < o.lo; bs.above += k > o.hi; bs.noUp += o.hi === Infinity;
    wBs.push(zAt(o.lo) - zAt(o.hi)); dIn.push(inEx - inBs); dW.push(wEx[n] - wBs[n]);
  }
  return { ex, bs, boot, wEx: L.meanSE(wEx), wBs: boot ? L.meanSE(wBs) : null, dIn: boot ? L.meanSE(dIn) : null, dW: boot ? L.meanSE(dW) : null };
}

// ---------------------------------------------------------------- main
L.study({ S: 'S271', seed: SEED }, async () => {
  const { jobs } = L.args({});
  const worlds = L.grid({ law: L.range(LAWS.length), J: [5, 10, 20, 40, 160], z: [0.2, 0.5, 0.8] }).map((p, i) => ({ ...p, i }));
  const rows = await L.mapWorlds(__filename, worlds, runWorld, jobs, (p) => p.J * (p.law >= 4 ? 10 : 1));
  const pc = (x, n) => (100 * x / n).toFixed(1).padStart(5);
  P('Coverage of the true k, % (nominal 95). exact: 20,000 draws; kRange and widths: the first 4,000. below/above: the true k lies below/above the interval.');
  P('  z   J | exact: in  below  above  empty  no upper  width | kRange: in  below  above  no upper  width | exact − kRange: coverage (2 se), width (2 se)');
  let law = -1;
  worlds.forEach((p, i) => {
    const o = rows[i], e = o.ex;
    if (p.law !== law) { law = p.law; P(LAWS[law].name); }
    let s = `${p.z.toFixed(1)} ${String(p.J).padStart(3)} | ${pc(e.in, R)} ${pc(e.below, R)} ${pc(e.above, R)} ${pc(e.empty, R)} ${pc(e.noUp, RB)}  ${o.wEx.m.toFixed(3)}`;
    if (o.boot) s += ` | ${pc(o.bs.in, RB)} ${pc(o.bs.below, RB)} ${pc(o.bs.above, RB)} ${pc(o.bs.noUp, RB)}  ${o.wBs.m.toFixed(3)} | ${(100 * o.dIn.m).toFixed(1)} (${(200 * o.dIn.se).toFixed(1)}), ${o.dW.m.toFixed(3)} (${(2 * o.dW.se).toFixed(3)})`;
    if (e.bad) s += `  [σ̂² = 0 in ${e.bad} draws, counted as misses]`;
    P(s);
  });
});
