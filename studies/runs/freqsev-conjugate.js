// S116. Purpose: Finding 72 beyond Poisson–gamma. Split pricing φ̂ψ̂ (BS frequency × BS severity
// given N claims) against BS on the totals, exact sums over N and quadrature over the prior, in
// conjugate one-statistic count families (Poisson–gamma, binomial–beta, negative binomial with
// size r₀W and a beta prior on p) and the non-conjugate NB-given-φ (size 2) with a gamma prior.
// Under conjugacy BS frequency = E[φ | N] (Diaconis–Ylvisaker), so the ratio must be ≤ 1
// (Lean FreqSev.split_le_affine_of_condExp_affine); the non-conjugate case may exceed 1.
// Severity: ψ with mean 1, CV(ψ) = τ_Y; claims given ψ with sd σ; M_Y(N) = τ²σ²/(Nτ² + σ²).
// Run: node studies/runs/freqsev-conjugate.js
'use strict';

const lgamma = (x) => {
  // Lanczos
  const g = 7, c = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313,
    -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
  if (x < 0.5) return Math.log(Math.PI / Math.sin(Math.PI * x)) - lgamma(1 - x);
  x -= 1; let a = c[0]; const t = x + g + 0.5;
  for (let i = 1; i < g + 2; i++) a += c[i] / (x + i);
  return 0.5 * Math.log(2 * Math.PI) + (x + 0.5) * Math.log(t) - t + Math.log(a);
};

// prior grid: log-spaced θ with weights ∝ density·θ (midpoint rule in log θ), normalized
function grid(logDens, lo, hi, K = 3000) {
  const th = [], w = []; const a = Math.log(lo), b = Math.log(hi), h = (b - a) / K;
  for (let k = 0; k < K; k++) { const t = Math.exp(a + (k + 0.5) * h); th.push(t); w.push(logDens(t) + Math.log(t)); }
  const m = Math.max(...w); let s = 0;
  for (let k = 0; k < K; k++) { w[k] = Math.exp(w[k] - m); s += w[k]; }
  return { th, w: w.map((x) => x / s) };
}
const gammaPrior = (mean, cv) => { const k = 1 / (cv * cv), r = k / mean;
  return grid((x) => (k - 1) * Math.log(x) - r * x, mean * 1e-9, mean * (1 + 60 * cv)); };

// family: { prior: {th, w}, phi(θ), logp(n, θ), nmax }
function compare(fam, tauY, sig) {
  const { th, w } = fam.prior, K = th.length, nmax = fam.nmax;
  const EY2 = 1 + tauY * tauY, s2 = sig * sig, t2 = tauY * tauY;
  const MY = (n) => t2 * s2 / (n * t2 + s2);
  // joint sums over n: P(n), E[φ;n], E[φ²;n]
  const Pn = new Float64Array(nmax + 1), A1 = new Float64Array(nmax + 1), A2 = new Float64Array(nmax + 1);
  let lost = 0;
  for (let k = 0; k < K; k++) {
    const f = fam.phi(th[k]); let tot = 0;
    for (let n = 0; n <= nmax; n++) {
      const p = Math.exp(fam.logp(n, th[k])) * w[k]; tot += p;
      Pn[n] += p; A1[n] += p * f; A2[n] += p * f * f;
    }
    lost += Math.max(0, w[k] - tot);
  }
  let EN = 0, EN2 = 0, Ef = 0, Ef2 = 0, EfN = 0;
  for (let n = 0; n <= nmax; n++) { EN += n * Pn[n]; EN2 += n * n * Pn[n]; Ef += A1[n]; Ef2 += A2[n]; EfN += n * A1[n]; }
  const VN = EN2 - EN * EN, b = (EfN - Ef * EN) / VN, a = Ef - b * EN;
  // split: E[φ̂²M_Y(N)] + E[ψ²]E[(φ − φ̂)²] + 2E[φ̂ M_Y(N)(E[φ|N] − φ̂)]
  let split = 0, gapBayes = 0;
  for (let n = 0; n <= nmax; n++) {
    if (Pn[n] <= 0) continue;
    const fh = a + b * n, pm = A1[n] / Pn[n], cond2 = A2[n] / Pn[n];
    split += Pn[n] * (fh * fh * MY(n) + EY2 * (cond2 - 2 * fh * pm + fh * fh) + 2 * fh * MY(n) * (pm - fh));
    gapBayes += Pn[n] * (fh - pm) ** 2;
  }
  // totals: Var(φψ) − Cov(φψ, T)²/Var(T)
  const VP = Ef2 * EY2 - Ef * Ef, VT = s2 * EN + EY2 * EN2 - EN * EN, CPT = EY2 * EfN - Ef * EN;
  const totals = VP - CPT * CPT / VT;
  return { ratio: split / totals, gapBayes: gapBayes / (Ef2 - Ef * Ef), lost };
}

const fams = {
  'Poisson–gamma': (lam, cv, W) => ({ prior: gammaPrior(lam, cv), phi: (x) => x,
    logp: (n, x) => -W * x + n * Math.log(W * x) - lgamma(n + 1) }),
  'binomial–beta': (lam, cv, W) => {
    const v = (cv * lam) ** 2; if (v >= lam * (1 - lam)) return null;
    const s = lam * (1 - lam) / v - 1, al = lam * s, be = (1 - lam) * s;
    return { prior: grid((p) => p >= 1 ? -Infinity : (al - 1) * Math.log(p) + (be - 1) * Math.log(1 - p), 1e-12, 1 - 1e-12),
      phi: (p) => p, nmax: W,
      logp: (n, p) => n > W ? -Infinity : lgamma(W + 1) - lgamma(n + 1) - lgamma(W - n + 1) + n * Math.log(p) + (W - n) * Math.log1p(-p) };
  },
  'NB–beta r0=0.5': (lam, cv, W) => nbBeta(lam, cv, W, 0.5),
  'NB–beta r0=2': (lam, cv, W) => nbBeta(lam, cv, W, 2),
  'NB(size 2)|φ, gamma (non-conj.)': (lam, cv, W) => ({ prior: gammaPrior(lam, cv), phi: (x) => x,
    logp: (n, x) => { const mu = W * x, r = 2, p = r / (r + mu);
      return lgamma(n + r) - lgamma(r) - lgamma(n + 1) + r * Math.log(p) + n * Math.log1p(-p); } }),
};
// N | p ~ NB(r = r0 W, p), φ = r0(1 − p)/p; x = φ/r0 ~ BetaPrime(b, a): a = 2 + (1 + m)/(m cv²), b = m(a − 1)
function nbBeta(lam, cv, W, r0) {
  const m = lam / r0, a = 2 + (1 + m) / (m * cv * cv), b = m * (a - 1), r = r0 * W;
  return { prior: grid((x) => (b - 1) * Math.log(x) - (a + b) * Math.log1p(x), m * 1e-9, m * 1e4),
    phi: (x) => r0 * x,
    logp: (n, x) => lgamma(n + r) - lgamma(r) - lgamma(n + 1) - r * Math.log1p(x) + n * (Math.log(x) - Math.log1p(x)) };
}

const lams = [0.05, 0.2, 0.5], cvs = [0.25, 0.5, 1], Ws = [1, 10, 100], tauYs = [0.25, 1], sigs = [0.3, 1, 3];
console.log('Split (BS frequency × BS severity) against BS on the totals: MSE ratio, exact sums.');
console.log(`Grid: λ̄ ${lams}, CV(φ) ${cvs}, W ${Ws}, CV(ψ) ${tauYs}, σ/m_Y ${sigs}.`);
console.log('gap = max E(φ̂_BS − E[φ|N])² / Var φ (0 under conjugacy, up to quadrature).\n');
console.log('family                              worlds   min ratio  max ratio  #>1   max gap   argmax (λ̄, CV φ, W, CV ψ, σ)');
for (const [name, mk] of Object.entries(fams)) {
  let lo = Infinity, hi = -Infinity, over = 0, cnt = 0, gmax = 0, arg = '';
  for (const lam of lams) for (const cv of cvs) for (const W of Ws) {
    const f = mk(lam, cv, W); if (!f) continue;
    if (f.nmax === undefined) f.nmax = Math.ceil(W * lam * (1 + 40 * cv) + 40 * Math.sqrt(W * lam + 1) + 60);
    for (const tY of tauYs) for (const sg of sigs) {
      const r = compare(f, tY, sg); cnt++;
      if (r.ratio < lo) lo = r.ratio;
      if (r.ratio > hi) { hi = r.ratio; arg = `(${lam}, ${cv}, ${W}, ${tY}, ${sg})`; }
      if (r.ratio > 1 + 1e-9) over++;
      gmax = Math.max(gmax, r.gapBayes);
    }
  }
  console.log(`${name.padEnd(34)} ${String(cnt).padStart(6)}   ${lo.toFixed(5)}    ${hi.toFixed(5)}  ${String(over).padStart(4)}   ${gmax.toExponential(1)}   ${arg}`);
}
