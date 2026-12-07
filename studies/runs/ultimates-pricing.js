// S137. Estimated ultimates as pricing data (PLAN-ultimates U5; Finding 89, notes/ultimates-pricing.md §6): the closed-form table by
// simulation, with the development pattern and the credibility constant estimated, the Development world's year-level shock, and a
// hold-out on the CAS workers' comp companies that prices the next accident year from the cut triangles.
//
// World (A). R portfolios, J accident years, one pattern (the p-lists of §6, oldest year first; the oldest year's maturity p_1 is the
//   known tail anchor). Cell increments  X_{r,s,a} = U_{r,s} y_a + sqrt(s2 y_a) z   (w = 1, variance proportional to the pattern),
//   U_{r,s} = Theta_r + delta_{r,s},  Theta_r ~ (m, tau2),  delta ~ (0, nu2) the year-level shock (nu = 0: §6;  nu = 0.15 m: the
//   Development world's levelSd 0.15, additive instead of lognormal: moments only). kappa = s2 / tau2 as in §6 (tau = 0.1, m = 1).
//   Target: Theta_r (the portfolio's expected loss ratio for next year); MSE of the price, averaged over portfolios and draws.
// Treatments of the accident-year ultimates as pricing data (all credibility-weighted with the assumed covariance diag(v) + tau2 11'):
//   cl      CL loss ratio  L = x/(w p),  v = nu2 + s2/(w p)             volume w p: exact under proportional variance (Finding 89 (ii))
//   exact   the same L treated as exact: v = nu2 + s2/w                  (§6 "as exact"; right nu2, s2, tau2, wrong volume)
//   exactR  as exact, but nu2, s2, tau2 refitted from the ultimates themselves (what a practitioner who believes them would do)
//   bfExt   BF with an external prior m (known mode: the true m; fitted mode and CAS: the collective's fitted mean): B = p L + (1-p) m,  v = nu2 + s2/w + MSE_BF,  MSE_BF = s2 (1-p)/w + (1-p)^2 (tau2 + nu2)
//   bfCC    BF with the Cape Cod prior of the portfolio's own triangle: B = p L + (1-p) rho,  rho = sum x / sum w p,  MSE_BF plus the
//           parameter error (1-p)^2 s2 / sum w p   (§6 "BF, Cape Cod")
//   mature  only years with p >= 0.99, as exact (throw the young years away); collective mean if there are none
//   coll    the collective mean (Z = 0)
// Modes: closed (formulas, known parameters, nu = 0: must reproduce §6), known (Monte Carlo, true parameters and pattern),
//   fit (pooled pattern from all R triangles' chain-ladder factors with the known tail anchor; nu2, s2 from the within-portfolio
//   spread, tau2 and m from the between-portfolio spread (DerSimonian-Laird), all from the triangles), own (the pattern from the
//   portfolio's own triangle only).
// World (B). CAS Schedule P workers' comp, 65 companies: cut at calendar c (accident years 1..c, cells with s + a <= c-1 seen), the
//   "ultimate" is the lag-Lf value (the data end at lag 10), price accident year c+1 = the lag-Lf loss ratio of the next year;
//   premium-weighted MSE; pooled chain-ladder pattern anchored at lag Lf (p = 1), the same fits, volumes = premium.
// Run: node studies/runs/ultimates-pricing.js [draws]   (default 2000)
'use strict';
const fs = require('fs'), path = require('path');
const DS = require('../../app/data-sets.js');

const PAT = { 'incurred 10': [1, .99, .97, .95, .92, .87, .8, .7, .55, .3], 'paid 10': [1, .95, .88, .8, .7, .58, .45, .32, .2, .08],
  'incurred 3': [.85, .7, .45], 'paid 3': [.5, .3, .1] };
const TREAT = ['cl', 'exact', 'exactR', 'bfExt', 'bfCC', 'mature', 'coll'];
const LABEL = { cl: 'CL, volume w·p', exact: 'CL as exact', exactR: 'CL as exact, refit', bfExt: 'BF, external prior', bfCC: 'BF, Cape Cod', mature: 'mature years only', coll: 'collective only' };

function rng(seed) {
  let a = seed >>> 0, spare = null;
  const u = () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  const n = () => { if (spare !== null) { const s = spare; spare = null; return s; } const u1 = u() || 1e-12, u2 = u(), r = Math.sqrt(-2 * Math.log(u1)); spare = r * Math.sin(2 * Math.PI * u2); return r * Math.cos(2 * Math.PI * u2); };
  return { u, n };
}

// ----------------------------------------------------------------------------------------------- the pricing step
/** BLUP of Theta from observations z with assumed Var = diag(v) + tau2 11', E z = m: m + tau2 sum a (z - m) / (1 + tau2 sum a), a = 1/v. */
function price(z, v, tau2, m) {
  let S = 0, T = 0;
  for (let i = 0; i < z.length; i++) { const a = 1 / v[i]; S += a; T += a * (z[i] - m); }
  return m + (tau2 * T) / (1 + tau2 * S);
}

/** Hierarchical fit of L[r][s] with Var(L_rs | Theta_r) = nu2 + s2 / V_rs and Var Theta_r = tau2 (moment estimators, no hand-set number). */
function fitHier(L, V) {
  const R = L.length;
  let nu2 = 0, s2 = 1, lastA = null, lastLb = null;
  for (let it = 0; it < 5; it++) {
    let Sw = 0, Sx = 0, Sxx = 0, Sy = 0, Sxy = 0;
    lastA = []; lastLb = [];
    for (let r = 0; r < R; r++) {
      const J = L[r].length, v = L[r].map((_, s) => nu2 + s2 / V[r][s]);
      let A = 0, T = 0; for (let s = 0; s < J; s++) { A += 1 / v[s]; T += L[r][s] / v[s]; }
      const Lb = T / A; lastA.push(A); lastLb.push(Lb);
      for (let s = 0; s < J; s++) {
        const e = L[r][s] - Lb, y = e * e + 1 / A, x = 1 / V[r][s], om = 1 / (v[s] * v[s]);
        Sw += om; Sx += om * x; Sxx += om * x * x; Sy += om * y; Sxy += om * x * y;
      }
    }
    const det = Sw * Sxx - Sx * Sx;
    let n2, q2;
    if (!(det > 1e-9 * Sw * Sxx)) { n2 = Sy / Sw; q2 = 0; }          // 1/V constant: one within variance, all of it nu2
    else { n2 = (Sy * Sxx - Sx * Sxy) / det; q2 = (Sw * Sxy - Sx * Sy) / det; }
    if (n2 < 0) { n2 = 0; q2 = Sxy / Sxx; }
    if (q2 < 0) { q2 = 0; n2 = Sy / Sw; }
    nu2 = Math.max(n2, 0); s2 = Math.max(q2, 0);
    if (nu2 === 0 && s2 === 0) s2 = 1e-12;
  }
  // between portfolios: DerSimonian-Laird on the portfolio means, variance 1/A_r given Theta
  const q = lastA, Sq = q.reduce((a, b) => a + b, 0), Sq2 = q.reduce((a, b) => a + b * b, 0);
  const mq = q.reduce((t, w, r) => t + w * lastLb[r], 0) / Sq;
  const Q = q.reduce((t, w, r) => t + w * (lastLb[r] - mq) ** 2, 0);
  const tau2 = Math.max(0, (Q - (R - 1)) / (Sq - Sq2 / Sq));
  let Sw = 0, Sm = 0; for (let r = 0; r < R; r++) { const om = 1 / (tau2 + 1 / lastA[r]); Sw += om; Sm += om * lastLb[r]; }
  return { nu2, s2, tau2, m: Sm / Sw };
}

/** All treatments' prices for portfolio data. x[r][s] latest cumulative, ph[r][s] maturity, w[r][s] volume.
 *  truth = { nu2, s2, tau2, m } for the known mode (then exactR = exact), null to fit. mExt: the external prior of BF. */
function treatments(x, ph, w, truth, mExt) {
  const R = x.length, L = x.map((row, r) => row.map((v, s) => v / (w[r][s] * ph[r][s])));
  const F1 = truth || fitHier(L, L.map((row, r) => row.map((_, s) => w[r][s] * ph[r][s])));
  const F2 = truth || fitHier(L, w);
  const { nu2, s2, tau2, m } = F1;
  if (!truth) mExt = m;   // fitted mode: the external prior is the collective's fitted mean (no free knowledge of the true one)
  const out = Object.fromEntries(TREAT.map((t) => [t, new Array(R)]));
  for (let r = 0; r < R; r++) {
    const J = x[r].length, p = ph[r], wr = w[r], Lr = L[r];
    let sx = 0, swp = 0; for (let s = 0; s < J; s++) { sx += x[r][s]; swp += wr[s] * p[s]; }
    const rho = sx / swp;
    out.cl[r] = price(Lr, p.map((q, s) => nu2 + s2 / (wr[s] * q)), tau2, m);
    out.exact[r] = price(Lr, wr.map((q) => nu2 + s2 / q), tau2, m);
    out.exactR[r] = price(Lr, wr.map((q) => F2.nu2 + F2.s2 / q), F2.tau2, F2.m);
    const mse = (s, extra) => s2 * (1 - p[s]) / wr[s] + (1 - p[s]) ** 2 * (tau2 + nu2 + extra);
    out.bfExt[r] = price(Lr.map((l, s) => p[s] * l + (1 - p[s]) * mExt), p.map((_, s) => nu2 + s2 / wr[s] + mse(s, 0)), tau2, m);
    out.bfCC[r] = price(Lr.map((l, s) => p[s] * l + (1 - p[s]) * rho), p.map((_, s) => nu2 + s2 / wr[s] + mse(s, s2 / swp)), tau2, m);
    const mat = []; for (let s = 0; s < J; s++) if (p[s] >= 0.99) mat.push(s);
    out.mature[r] = mat.length ? price(mat.map((s) => Lr[s]), mat.map((s) => nu2 + s2 / wr[s]), tau2, m) : m;
    out.coll[r] = m;
  }
  return { out, F1, F2 };
}

// ----------------------------------------------------------------------------------------------- closed form (§6)
function closedForm(p, kappa, nu) {
  const J = p.length, tau2 = 1, s2 = kappa, nu2 = nu * nu, one = new Array(J).fill(1);
  const vT = p.map((q) => nu2 + s2 / q);
  const wts = (v) => { let S = 0; for (const x of v) S += 1 / x; return v.map((x) => tau2 / x / (1 + tau2 * S)); };
  const mse = (c) => { let sc = 0, q = 0; for (let i = 0; i < J; i++) { sc += c[i]; q += c[i] * c[i] * vT[i]; } return tau2 - 2 * tau2 * sc + tau2 * sc * sc + q; };
  const Sp = p.reduce((a, b) => a + b, 0), pi = p.map((q) => q / Sp);
  const mseBF = (extra) => p.map((q) => s2 * (1 - q) + (1 - q) ** 2 * (tau2 + nu2 + extra));
  const best = mse(wts(vT));
  const aE = wts(p.map(() => nu2 + s2));
  const aB = wts(mseBF(0).map((e) => nu2 + s2 + e));
  const aC = wts(mseBF(s2 / Sp).map((e) => nu2 + s2 + e));
  let sumC = 0; for (let s = 0; s < J; s++) sumC += (1 - p[s]) * aC[s];
  const Z = (() => { let S = 0; for (const x of vT) S += 1 / x; return tau2 * S / (1 + tau2 * S); })();
  return { Z, best, exact: mse(aE) / best, bfExt: mse(aB.map((a, s) => p[s] * a)) / best, bfCC: mse(aC.map((a, t) => p[t] * a + pi[t] * sumC)) / best };
}

// ----------------------------------------------------------------------------------------------- persistent year effects (closed form)
/** Year effects delta_t AR(1) in accident-year order (oldest first, correlation phi^|s-t|), target Y = Theta + delta_next: the MSE of the
 *  treatments' exchangeable-assumption weights against the BLUP that knows the AR covariance. Units tau2 = 1, w = 1. */
function closedAR(p, kappa, nu, phi) {
  const J = p.length, tau2 = 1, s2 = kappa, nu2 = nu * nu;
  const Sg = Array.from({ length: J }, (_, i) => Array.from({ length: J }, (_, j) => tau2 + nu2 * phi ** Math.abs(i - j) + (i === j ? s2 / p[i] : 0)));
  const ell = Array.from({ length: J }, (_, i) => tau2 + nu2 * phi ** (J - i)), VY = tau2 + nu2;
  const solve = (A, b) => { const n = b.length, M = A.map((r, i) => r.concat([b[i]])); for (let c = 0; c < n; c++) { let q = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[q][c])) q = r; [M[c], M[q]] = [M[q], M[c]]; for (let r = c + 1; r < n; r++) { const f = M[r][c] / M[c][c]; for (let k = c; k <= n; k++) M[r][k] -= f * M[c][k]; } } const x = new Array(n); for (let r = n - 1; r >= 0; r--) { let t = M[r][n]; for (let k = r + 1; k < n; k++) t -= M[r][k] * x[k]; x[r] = t / M[r][r]; } return x; };
  const mse = (c) => { let q = 0, l = 0; for (let i = 0; i < J; i++) { l += c[i] * ell[i]; for (let j = 0; j < J; j++) q += c[i] * Sg[i][j] * c[j]; } return VY - 2 * l + q; };
  const best = mse(solve(Sg, ell));
  const wts = (v) => { let S = 0; for (const x of v) S += 1 / x; return v.map((x) => tau2 / x / (1 + tau2 * S)); };
  const Sp = p.reduce((a, b) => a + b, 0), pi = p.map((q) => q / Sp), mb = (extra) => p.map((q) => s2 * (1 - q) + (1 - q) ** 2 * (tau2 + nu2 + extra));
  const aCL = wts(p.map((q) => nu2 + s2 / q)), aE = wts(p.map(() => nu2 + s2)), aB = wts(mb(0).map((e) => nu2 + s2 + e)), aC = wts(mb(s2 / Sp).map((e) => nu2 + s2 + e));
  let sc = 0; for (let s = 0; s < J; s++) sc += (1 - p[s]) * aC[s];
  const r = (c) => mse(c) / best;
  // recency of the optimal weights: share of the total weight on the newest 3 years
  const cs = solve(Sg, ell), tot = cs.reduce((a, b) => a + b, 0);
  return { cl: r(aCL), exact: r(aE), bfExt: r(aB.map((a, s) => p[s] * a)), bfCC: r(aC.map((a, t) => p[t] * a + pi[t] * sc)), newest3: cs.slice(-3).reduce((a, b) => a + b, 0) / tot, best };
}

// ----------------------------------------------------------------------------------------------- world A
function chainPattern(C, a, anchor, J) {
  // C: list of cumulative rows; a[i] = last seen age index of row i; pooled link ratios, anchored P(J-1) = anchor
  const f = new Array(J - 1).fill(1);
  for (let k = 0; k < J - 1; k++) { let n = 0, d = 0; for (let i = 0; i < C.length; i++) if (a[i] >= k + 1) { n += C[i][k + 1]; d += C[i][k]; } if (d > 0 && n / d > 1) f[k] = n / d; }
  const P = new Array(J); P[J - 1] = anchor; for (let k = J - 2; k >= 0; k--) P[k] = Math.min(1, Math.max(0.01, P[k + 1] / f[k]));
  return P;
}

function simulate(cfg) {
  const { pat, kappa, nu, R, draws, seed } = cfg, p = PAT[pat], J = p.length, tau = 0.1, tau2 = tau * tau, s2 = kappa * tau2, m = 1;
  const P = p.slice().reverse(), y = P.map((v, a) => v - (a ? P[a - 1] : 0));   // P[a] = maturity at age index a
  const r = rng(seed), modes = ['known', 'fit', 'own'], truthPar = { nu2: nu * nu, s2, tau2, m };
  const mseD = Object.fromEntries(modes.map((md) => [md, Object.fromEntries(TREAT.map((t) => [t, new Float64Array(draws)]))]));
  const diag = { s2: [], nu2: [], tau2: [], kappa: [], tauZero: 0, pErr: [], pErrYoung: [] };
  const age = Array.from({ length: J }, (_, s) => J - 1 - s), w = Array.from({ length: R }, () => new Array(J).fill(1));
  for (let d = 0; d < draws; d++) {
    const Theta = [], C = [], x = [];
    for (let i = 0; i < R; i++) {
      const th = m + tau * r.n(); Theta.push(th);
      const rows = [], xr = [];
      for (let s = 0; s < J; s++) {
        const U = th + nu * r.n(), row = []; let c = 0;
        for (let a = 0; a <= age[s]; a++) { c += U * y[a] + Math.sqrt(s2 * y[a]) * r.n(); row.push(c); }
        rows.push(row); xr.push(c);
      }
      C.push(rows); x.push(xr);
    }
    const run = (md, ph, truth) => {
      const { out, F1 } = treatments(x, ph, w, truth, m);
      for (const t of TREAT) { let e = 0; for (let i = 0; i < R; i++) e += (out[t][i] - Theta[i]) ** 2; mseD[md][t][d] = e / R; }
      return F1;
    };
    run('known', Array.from({ length: R }, () => p), truthPar);
    const flat = [], fa = []; for (let i = 0; i < R; i++) for (let s = 0; s < J; s++) { flat.push(C[i][s]); fa.push(age[s]); }
    const Pp = chainPattern(flat, fa, p[0], J), php = age.map((a) => Pp[a]);
    const F = run('fit', Array.from({ length: R }, () => php), null);
    diag.s2.push(F.s2); diag.nu2.push(F.nu2); diag.tau2.push(F.tau2); diag.kappa.push(F.tau2 > 0 ? F.s2 / F.tau2 : Infinity);
    if (F.tau2 === 0) diag.tauZero++;
    for (let s = 0; s < J; s++) if (s >= J - 3 || s === J - 1) { /* collected below */ }
    diag.pErrYoung.push(php[J - 1] / p[J - 1] - 1); diag.pErr.push(php[Math.floor(J / 2)] / p[Math.floor(J / 2)] - 1);
    const phown = C.map((rows) => { const Po = chainPattern(rows, age, p[0], J); return age.map((a) => Po[a]); });
    run('own', phown, null);
  }
  return { mseD, diag, p, kappa, nu, R, draws, pat };
}

const mean = (a) => { let t = 0; for (const v of a) t += v; return t / a.length; };
const median = (a) => { const v = Array.from(a).filter(Number.isFinite).sort((x, y) => x - y); return v.length ? v[Math.floor(v.length / 2)] : NaN; };
/** ratio of mean MSEs (t / base) and its paired standard error over draws */
function ratio(t, b) {
  const mt = mean(t), mb = mean(b), n = t.length; let v = 0;
  for (let i = 0; i < n; i++) { const dd = t[i] - (mt / mb) * b[i]; v += dd * dd; }
  return { r: mt / mb, se: Math.sqrt(v / (n - 1) / n) / mb };
}
const f2 = (x) => (Number.isFinite(x) ? x.toFixed(2) : '  - ');

function reportSim(res, withOwn) {
  const { mseD, diag, p, kappa, nu, R, draws, pat } = res, cf = nu === 0 ? closedForm(p, kappa, 0) : null;
  const base = mseD.known.cl, bm = mean(base);
  const Zk = (() => { const tau2 = 1, v = p.map((q) => nu * nu + kappa / q); let S = 0; for (const x of v) S += 1 / x; return tau2 * S / (1 + tau2 * S); })();
  console.log(`\n== ${pat} | kappa ${kappa} | nu ${nu} | R ${R} | ${draws} draws | Z(known, w·p) ${Zk.toFixed(2)} | oracle MSE (CL, known) ${(bm * 1e3).toFixed(3)}e-3 (tau2 ${1e-2}) ==`);
  console.log('treatment            | closed  known (se)    fit (se)      ' + (withOwn ? 'own (se)       ' : '') + '| coll-relative: known fit');
  const coll = mean(mseD.known.coll);
  for (const t of TREAT) {
    const k = ratio(mseD.known[t], base), f = ratio(mseD.fit[t], base), o = ratio(mseD.own[t], base);
    const c = t === 'cl' ? 1 : (cf && cf[t] !== undefined ? cf[t] : NaN);
    console.log(`${LABEL[t].padEnd(21)}| ${f2(c).padStart(5)}   ${f2(k.r)} (${k.se.toFixed(2)})   ${f2(f.r)} (${f.se.toFixed(2)})   ` + (withOwn ? `${f2(o.r)} (${o.se.toFixed(2)})   ` : '') + `| ${(mean(mseD.known[t]) / coll).toFixed(2)}  ${(mean(mseD.fit[t]) / coll).toFixed(2)}`);
  }
  const kap = diag.kappa.filter(Number.isFinite);
  console.log(`fit: median kappa-hat ${median(kap).toFixed(2)} (true ${kappa}), s2-hat/s2 ${median(diag.s2.map((v) => v / (kappa * 1e-2))).toFixed(2)}, nu2-hat median ${median(diag.nu2).toExponential(1)} (true ${(nu * nu).toExponential(1)}), tau2-hat/tau2 median ${median(diag.tau2.map((v) => v / 1e-2)).toFixed(2)}, tau2-hat = 0 in ${(100 * diag.tauZero / draws).toFixed(0)}%; pooled p-hat error: youngest year median ${(100 * median(diag.pErrYoung)).toFixed(1)}%, middle ${(100 * median(diag.pErr)).toFixed(1)}%`);
}

// ----------------------------------------------------------------------------------------------- world B: CAS hold-out
function casHoldout(ds, measure, Lf, cuts) {
  const cos = DS.usable(ds), acc = Object.fromEntries(TREAT.map((t) => [t, []])), W = [];
  const rows = [];
  for (const c of cuts) {
    // companies with all used cells and the target positive
    const use = [];
    for (const co of cos) {
      let ok = co.prem.slice(0, c + 1).every((v) => v > 0) && co[measure][c][Lf - 1] > 0;
      for (let s = 0; s < c && ok; s++) for (let a = 0; a <= Math.min(c - 1 - s, Lf - 1); a++) if (!(co[measure][s][a] > 0)) ok = false;
      if (ok) use.push(co);
    }
    const ages = Array.from({ length: c }, (_, s) => Math.min(c - 1 - s, Lf - 1));
    const flat = [], fa = [];
    for (const co of use) for (let s = 0; s < c; s++) { flat.push(co[measure][s].slice(0, Lf)); fa.push(ages[s]); }
    const Pp = chainPattern(flat, fa, 1, Lf), ph = ages.map((a) => Pp[a]);
    const x = use.map((co) => ages.map((a, s) => co[measure][s][a])), w = use.map((co) => co.prem.slice(0, c));
    const res = treatments(x, use.map(() => ph), w, null, null), F1 = res.F1, ww = w;
    const target = use.map((co) => co[measure][c][Lf - 1] / co.prem[c]), wt = use.map((co) => co.prem[c]);
    const err = Object.fromEntries(TREAT.map((t) => [t, res.out[t].map((v, i) => (v - target[i]) ** 2)]));
    const wsum = wt.reduce((a, b) => a + b, 0);
    const wm = (e) => e.reduce((t, v, i) => t + wt[i] * v, 0) / wsum;
    const pair = (t) => { const d = err[t].map((v, i) => v - err.cl[i]), D = wm(d); let v = 0; for (let i = 0; i < d.length; i++) v += (wt[i] / wsum) ** 2 * (d[i] - D) ** 2; return { D, se: Math.sqrt(v) }; };
    const zs = use.map((co, i) => { let S = 0; for (let s = 0; s < c; s++) S += 1 / (F1.nu2 + F1.s2 / (w[i][s] * ph[s])); return F1.tau2 * S / (1 + F1.tau2 * S); }).sort((a, b) => a - b);
    rows.push({ c, n: use.length, Zmed: zs[Math.floor(zs.length / 2)], mse: Object.fromEntries(TREAT.map((t) => [t, wm(err[t])])), pair: Object.fromEntries(TREAT.map((t) => [t, pair(t)])), F: F1, p1: ph[c - 1], pOld: ph[0] });
    use.forEach((_, i) => { for (const t of TREAT) acc[t].push({ e: err[t][i], wgt: wt[i] / wsum / cuts.length, cl: err.cl[i] }); });
  }
  console.log(`\n== CAS workers' comp, ${DS.MEASURES[measure].toLowerCase()}, ultimate := lag ${Lf}; price accident year c+1 from accident years 1..c (premium-weighted MSE x 1e3 of the loss ratio; "vs CL" = MSE − MSE of CL w·p, paired se over companies) ==`);
  console.log('c  n    p-hat(newest)  median Z (CL) | ' + TREAT.map((t) => LABEL[t].slice(0, 14).padEnd(14)).join(' '));
  for (const r of rows) {
    console.log(`${r.c}  ${String(r.n).padStart(2)}   ${r.p1.toFixed(2).padStart(6)}        ${r.Zmed.toFixed(2).padStart(6)}      | ` + TREAT.map((t) => (r.mse[t] * 1e3).toFixed(2).padStart(14)).join(' '));
  }
  console.log('vs CL (x1e3, ± paired se; negative = better than CL w·p):');
  for (const r of rows) console.log(`${r.c}  ` + TREAT.filter((t) => t !== 'cl').map((t) => `${LABEL[t].slice(0, 12)} ${(r.pair[t].D * 1e3).toFixed(2)}±${(r.pair[t].se * 1e3).toFixed(2)}`).join('  '));
  const tot = {}; for (const t of TREAT) { let mse = 0, D = 0, v = 0; const a = acc[t]; for (const q of a) { mse += q.wgt * q.e; D += q.wgt * (q.e - q.cl); } for (const q of a) v += q.wgt * q.wgt * (q.e - q.cl - D) ** 2; tot[t] = { mse, D, se: Math.sqrt(v) }; }
  console.log('all cuts, equal weight per cut: ' + TREAT.map((t) => `${LABEL[t].slice(0, 12)} ${(tot[t].mse * 1e3).toFixed(2)}${t === 'cl' ? '' : ` (${(tot[t].D * 1e3).toFixed(2)}±${(tot[t].se * 1e3 * Math.sqrt(cuts.length)).toFixed(2)})`}`).join('  '));
  return { rows, tot };
}

// ----------------------------------------------------------------------------------------------- main
module.exports = { closedForm, closedAR, fitHier, treatments, price, chainPattern, rng, PAT };
if (require.main !== module) return;
const draws = +(process.argv[2] || 2000);
console.log('S137: estimated ultimates as pricing data. Ratios = MSE of the price of Theta / MSE of the oracle (CL loss ratios, volume w·p, true parameters); closed = formulas of notes/ultimates-pricing.md §6.');
console.log('Treatments: ' + TREAT.map((t) => `${t} = ${LABEL[t]}`).join('; ') + '. Modes: known = true parameters and pattern; fit = pooled pattern + fitted nu2, s2, tau2, m; own = pattern from the portfolio\'s own triangle.');

console.log('\n######## (1) the closed form of §6 (nu = 0), my evaluation, for the comparison with the note ########');
for (const pat of Object.keys(PAT)) for (const kappa of [1, 3, 10]) {
  const c = closedForm(PAT[pat], kappa, 0);
  console.log(`${pat.padEnd(13)} kappa ${String(kappa).padStart(2)}  Z ${c.Z.toFixed(2)}  as exact ${c.exact.toFixed(2)}  BF ext ${c.bfExt.toFixed(2)}  BF Cape Cod ${c.bfCC.toFixed(2)}`);
}

console.log('\n######## (2) Monte Carlo, R = 20 portfolios, nu = 0 (the world of §6) ########');
let seed = 100;
for (const pat of Object.keys(PAT)) for (const kappa of [1, 3, 10]) reportSim(simulate({ pat, kappa, nu: 0, R: 20, draws, seed: seed++ }), pat.endsWith('10') && kappa === 3);

console.log('\n######## (3) with the Development world\'s year-level shock (nu = 0.15 m, tau = 0.1 m), R = 20 ########');
for (const pat of Object.keys(PAT)) for (const kappa of [1, 3, 10]) reportSim(simulate({ pat, kappa, nu: 0.15, R: 20, draws, seed: seed++ }), false);

console.log('\n######## (4) few portfolios (R = 6), nu = 0 ########');
for (const pat of ['incurred 10', 'paid 10', 'paid 3']) for (const kappa of [1, 3]) reportSim(simulate({ pat, kappa, nu: 0, R: 6, draws, seed: seed++ }), false);

console.log('\n######## (6) closed form: persistent year effects (AR(1), correlation phi between neighbouring accident years), nu = 0.15 m = 1.5 tau; target the NEXT year\'s expected level Theta + delta; MSE of the exchangeable-assumption prices / MSE of the BLUP that knows the AR covariance ########');
for (const pat of ['incurred 10', 'paid 10', 'paid 3']) for (const kappa of [1, 3, 10]) for (const phi of [0, 0.5, 0.9]) {
  const c = closedAR(PAT[pat], kappa, 1.5, phi);
  console.log(`${pat.padEnd(12)} kappa ${String(kappa).padStart(2)} phi ${phi.toFixed(1)}  oracle weight on newest 3 years ${c.newest3.toFixed(2)} | CL w·p ${c.cl.toFixed(2)}  as exact ${c.exact.toFixed(2)}  BF ext ${c.bfExt.toFixed(2)}  BF Cape Cod ${c.bfCC.toFixed(2)}`);
}

console.log('\n######## (5) CAS Schedule P workers\' comp hold-out ########');
const ds = DS.casParse(fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8'));
for (const measure of ['incur', 'paid']) {
  casHoldout(ds, measure, 6, [6, 7, 8, 9]);
  casHoldout(ds, measure, 8, [8, 9]);
}
