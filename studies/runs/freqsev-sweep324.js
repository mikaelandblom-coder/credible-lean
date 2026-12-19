// Finding 71, the numerical sweep: split pricing φ̂ψ̂ (BS frequency × BS severity given the counts)
// against BS on the totals, known collectives, Poisson counts with a gamma prior on φ, exact sums
// over N (negative binomial marginal; no simulation). 324 worlds = 4·3·3·3·3:
//   λ̄ (mean rate) 0.05, 0.2, 0.5, 1; CV(φ) 0.05, 0.3, 1; W (exposure) 1, 50, 2000;
//   CV(ψ) = τ_Y/m_Y 0.05, 0.3, 1; per-claim CV σ/m_Y 0.3, 1, 3.   (m_Y = 1)
// Formulas as in Finding 71 / S116 (freqsev-conjugate.js): φ ~ Gamma(α, β), α = 1/CV(φ)², β = α/λ̄;
// N | φ ~ Poisson(Wφ); φ̂ = E[φ | N] = (α + N)/(β + W) (the BS frequency, affine in N);
// severity: ψ mean 1, variance τ_Y²; claims given ψ variance σ²; M_Y(N) = τ_Y²σ²/(Nτ_Y² + σ²).
//   split  = E[φ̂² M_Y(N)] + E[ψ²] E(φ − φ̂)² + 2E[φ̂ M_Y(N)(E[φ|N] − φ̂)]   (last term 0 here)
//   totals = Var(φψ) − Cov(φψ, T)²/Var(T), T = total claims (best affine in the totals).
// Reports min / max of split/totals, the number of worlds above 1, and the edge cases
// (equal to rounding where CV(φ) = 1 and σ = τ_Y, Finding 72: k = σ²/τ_Y² = α).
// Run: node studies/runs/freqsev-sweep324.js (output in freqsev-sweep324.out.txt).
'use strict';

const lgamma = (x) => {
  const g = 7, c = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313,
    -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
  if (x < 0.5) return Math.log(Math.PI / Math.sin(Math.PI * x)) - lgamma(1 - x);
  x -= 1; let a = c[0]; const t = x + g + 0.5;
  for (let i = 1; i < g + 2; i++) a += c[i] / (x + i);
  return 0.5 * Math.log(2 * Math.PI) + (x + 0.5) * Math.log(t) - t + Math.log(a);
};

function world(lam, cvF, W, tauY, sig) {
  const al = 1 / (cvF * cvF), be = al / lam;                 // φ ~ Gamma(shape al, rate be)
  const p = be / (be + W);                                     // N ~ NB(size al, success prob p)
  const mean = al * (1 - p) / p, sd = Math.sqrt(al * (1 - p)) / p;
  const nmax = Math.ceil(mean + 40 * sd + 200);
  const t2 = tauY * tauY, s2 = sig * sig, EY2 = 1 + t2;
  const MY = (n) => t2 * s2 / (n * t2 + s2);
  let Ef = 0, Ef2 = 0, EN = 0, EN2 = 0, EfN = 0, tot = 0, split = 0;
  for (let n = 0; n <= nmax; n++) {
    const Pn = Math.exp(lgamma(n + al) - lgamma(al) - lgamma(n + 1) + al * Math.log(p) + n * Math.log1p(-p));
    const fh = (al + n) / (be + W), v = (al + n) / ((be + W) ** 2);     // E[φ|N], Var[φ|N]
    tot += Pn; Ef += Pn * fh; Ef2 += Pn * (fh * fh + v); EN += n * Pn; EN2 += n * n * Pn; EfN += n * Pn * fh;
    split += Pn * (fh * fh * MY(n) + EY2 * v);                         // φ̂ = E[φ|N]: cross terms vanish
  }
  const VP = Ef2 * EY2 - Ef * Ef, VT = s2 * EN + EY2 * EN2 - EN * EN, CPT = EY2 * EfN - Ef * EN;
  return { ratio: split / (VP - CPT * CPT / VT), mass: tot, ef: Ef };
}

const lams = [0.05, 0.2, 0.5, 1], cvs = [0.05, 0.3, 1], Ws = [1, 50, 2000], tauYs = [0.05, 0.3, 1], sigs = [0.3, 1, 3];
let lo = Infinity, hi = -Infinity, over = 0, cnt = 0, argLo = '', argHi = '', badMass = 0, badMean = 0;
const edge = [], byCvF = {};
for (const lam of lams) for (const cv of cvs) for (const W of Ws) for (const tY of tauYs) for (const sg of sigs) {
  const r = world(lam, cv, W, tY, sg); cnt++;
  const tag = `(λ̄ ${lam}, CV φ ${cv}, W ${W}, CV ψ ${tY}, σ ${sg})`;
  if (r.ratio < lo) { lo = r.ratio; argLo = tag; }
  if (r.ratio > hi) { hi = r.ratio; argHi = tag; }
  if (r.ratio > 1 + 1e-9) over++;
  badMass = Math.max(badMass, Math.abs(1 - r.mass)); badMean = Math.max(badMean, Math.abs(r.ef / lam - 1));
  (byCvF[cv] ||= []).push(r.ratio);
  if (cv === 1 && tY === sg) edge.push(r.ratio);
}
console.log('Split (BS frequency × BS severity) against BS on the totals, known collectives, Poisson counts, gamma prior on φ.');
console.log(`Grid (m_Y = 1): λ̄ ${lams}; CV(φ) ${cvs}; W ${Ws}; CV(ψ) ${tauYs}; per-claim CV ${sigs}.`);
console.log(`Worlds: ${cnt}.  Exact-sum checks: max |Σ P(N) − 1| = ${badMass.toExponential(1)}, max |E φ̂/λ̄ − 1| = ${badMean.toExponential(1)}`);
console.log(`MSE ratio split/totals: min ${lo.toFixed(4)} at ${argLo}`);
console.log(`                        max ${hi.toFixed(5)} at ${argHi}`);
console.log(`Worlds above 1 (beyond 1e-9): ${over}`);
for (const cv of cvs) { const a = byCvF[cv]; console.log(`  CV(φ) ${cv}: ratio ${Math.min(...a).toFixed(4)} – ${Math.max(...a).toFixed(5)} over ${a.length} worlds`); }
console.log(`Edge case CV(φ) = 1 and σ = CV(ψ) (equality, Finding 72): ${edge.length} worlds (σ ∈ {0.3, 1}), ratios ${edge.map((x) => x.toFixed(6)).join(' ')}`);
