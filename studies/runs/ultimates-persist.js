// S138. Persistent accident-year effects and a fitted year-persistence in the pricing step (PLAN-ultimates U5, target T7; Finding 89, S137).
//
// World (A'). As S137's world A (R portfolios, J accident years, pattern p, cell increments U_{r,s} y_a + sqrt(s2 y_a) z, Theta_r ~ (1, tau^2), w = 1) but the
//   year effects are an AR(1) along accident years: U_{r,s} = Theta_r + delta_{r,s}, delta_{r,s} = phi delta_{r,s-1} + sqrt(1 - phi^2) nu z, stationary, variance nu^2
//   (nu = 0.15 m = 1.5 tau, the Development world's level shock). Target: the NEXT accident year's level Y_r = Theta_r + delta_{r,J}.
// Fitted year-persistence. The pricing step is the Core BLUP  m + l' K^-1 (L - m)  with  K = tau2 11' + nu2 Phi(phi) + diag(s2 / (w p))  (Phi_ij = phi^|i-j|),
//   l_i = tau2 + nu2 phi^(J-i)  (the level covariance of year i with the next year), L the chain-ladder loss ratios. Parameters from the triangles only (no hand-set number):
//   (nu2, s2, phi) by weighted least squares on the within-portfolio VARIOGRAM  E (L_s - L_t)^2 = 2 nu2 (1 - phi^|s-t|) + s2 (1/V_s + 1/V_t)  (Theta cancels, so no centring
//   bias; V = w p; weights 1/prediction^2, three passes; phi on a grid of 0 ... 0.98 profiled, (nu2, s2) by non-negative 2x2 least squares), then tau2 and m by
//   DerSimonian-Laird on the portfolio GLS means with their own AR covariance.
// Treatments (ratio to the ORACLE = the same BLUP with true phi, nu2, s2, tau2, m, true pattern):
//   cl      S137's exchangeable CL w p  (fitHier, K = tau2 11' + diag(nu2 + s2/(w p)))     exact  S137's "as exact" (volume w)
//   ar      K_level(phi-hat) + diag(s2-hat/(w p-hat))   (T7)                                ar0    the same fit procedure with phi forced to 0 (what the new fit costs without persistence)
//   arTrue  phi known, the rest fitted                                                       arExact  ar's parameters, volume w instead of w p (treat young years as exact)
// CAS (B): as S137, plus a market (accident-year, common to companies) factor: g_s = volume-weighted mean over companies of L_{r,s} minus its average over s; L~ = L - g;
//   cal* = ar fitted on L~ (calLast0: phi forced to 0) plus a forecast of next year's market level (mean: 0; last: g_{c-1}; trend: OLS line of g_s, extrapolated). Diagnostics: bias^2 share of the MSE
//   (a market-wide error is a common bias per cut).
// Run: node studies/runs/ultimates-persist.js [draws]   (default 1000)
'use strict';
const fs = require('fs'), path = require('path');
const DS = require('../../app/data-sets.js');
const U = require('./ultimates-pricing.js');
const { closedAR, fitHier, treatments, chainPattern, rng, PAT } = U;

const mean = (a) => { let t = 0; for (const v of a) t += v; return t / a.length; };
const median = (a) => { const v = Array.from(a).filter(Number.isFinite).sort((x, y) => x - y); return v.length ? v[Math.floor(v.length / 2)] : NaN; };
const f2 = (x) => (Number.isFinite(x) ? x.toFixed(2) : '  - ');

function solve(A, b) {
  const n = b.length, M = A.map((r, i) => r.concat([b[i]]));
  for (let c = 0; c < n; c++) {
    let q = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[q][c])) q = r;
    [M[c], M[q]] = [M[q], M[c]];
    for (let r = c + 1; r < n; r++) { const f = M[r][c] / M[c][c]; if (f) for (let k = c; k <= n; k++) M[r][k] -= f * M[c][k]; }
  }
  const x = new Array(n);
  for (let r = n - 1; r >= 0; r--) { let t = M[r][n]; for (let k = r + 1; k < n; k++) t -= M[r][k] * x[k]; x[r] = t / M[r][r]; }
  return x;
}

// ----------------------------------------------------------------------------------------------- fit and price
const PHIS = Array.from({ length: 50 }, (_, i) => 0.02 * i);   // 0 ... 0.98
/** Fit (phi, nu2, s2, tau2, m) from L[r][s] (accident years oldest first) with volumes V[r][s] = w p. phiFix: a number to force phi (0 = no persistence). */
function fitAR(L, V, phiFix) {
  const R = L.length, J = L[0].length, F0 = fitHier(L, V);
  let nu2 = F0.nu2, s2 = F0.s2, phi = phiFix == null ? 0 : phiFix;
  const pairs = [];
  for (let r = 0; r < R; r++) for (let s = 0; s < J; s++) for (let t = s + 1; t < J; t++) pairs.push([t - s, (L[r][s] - L[r][t]) ** 2, 1 / V[r][s] + 1 / V[r][t]]);
  const md = mean(pairs.map((q) => q[1]));
  const grid = phiFix == null ? PHIS : [phiFix];
  for (let it = 0; it < 3; it++) {
    const S = Array.from({ length: J }, () => new Float64Array(6));
    for (const [k, d, q] of pairs) {
      const pred = Math.max(2 * nu2 * (1 - phi ** k) + s2 * q, 0.05 * md), w = 1 / (pred * pred), a = S[k];
      a[0] += w; a[1] += w * q; a[2] += w * q * q; a[3] += w * d; a[4] += w * q * d; a[5] += w * d * d;
    }
    let best = Infinity, bn = 0, bs = 0, bp = phi;
    for (const ph of grid) {
      let a11 = 0, a12 = 0, a22 = 0, b1 = 0, b2 = 0, dd = 0;
      for (let k = 1; k < J; k++) { const g = 2 * (1 - ph ** k), a = S[k]; a11 += g * g * a[0]; a12 += g * a[1]; a22 += a[2]; b1 += g * a[3]; b2 += a[4]; dd += a[5]; }
      let n2 = 0, q2 = 0;
      if (a11 > 0 && a22 > 0) {
        const det = a11 * a22 - a12 * a12;
        if (det > 1e-12 * a11 * a22) { n2 = (b1 * a22 - b2 * a12) / det; q2 = (a11 * b2 - a12 * b1) / det; } else { n2 = b1 / a11; q2 = 0; }
        if (n2 < 0) { n2 = 0; q2 = b2 / a22; }
        if (q2 < 0) { q2 = 0; n2 = b1 / a11; }
        n2 = Math.max(n2, 0); q2 = Math.max(q2, 0);
      }
      const sse = dd - 2 * (n2 * b1 + q2 * b2) + n2 * n2 * a11 + 2 * n2 * q2 * a12 + q2 * q2 * a22;
      if (best === Infinity || sse < best - 1e-12 * Math.abs(best)) { best = sse; bn = n2; bs = q2; bp = ph; }
    }
    nu2 = bn; s2 = bs; phi = bp;
    if (nu2 === 0 && s2 === 0) s2 = 1e-12;
  }
  if (nu2 === 0) phi = phiFix == null ? 0 : phiFix;
  // tau2, m: DerSimonian-Laird on GLS portfolio means with the AR covariance
  const A = [], Lb = [], ones = new Array(J).fill(1);
  for (let r = 0; r < R; r++) {
    const Sg = Array.from({ length: J }, (_, i) => Array.from({ length: J }, (_, j) => nu2 * phi ** Math.abs(i - j) + (i === j ? s2 / V[r][i] : 0)));
    const x = solve(Sg, ones), y = solve(Sg, L[r]);
    const a = x.reduce((p, c) => p + c, 0); A.push(a); Lb.push(y.reduce((p, c) => p + c, 0) / a);
  }
  const Sq = A.reduce((a, b) => a + b, 0), Sq2 = A.reduce((a, b) => a + b * b, 0), mq = A.reduce((t, w, r) => t + w * Lb[r], 0) / Sq;
  const Q = A.reduce((t, w, r) => t + w * (Lb[r] - mq) ** 2, 0);
  const tau2 = Math.max(0, (Q - (R - 1)) / (Sq - Sq2 / Sq));
  let Sw = 0, Sm = 0; for (let r = 0; r < R; r++) { const om = 1 / (tau2 + 1 / A[r]); Sw += om; Sm += om * Lb[r]; }
  return { phi, nu2, s2, tau2, m: Sm / Sw };
}

/** Core BLUP of next year's level from L (oldest first) with volumes vol: m + l' K^-1 (L - m), K = tau2 11' + nu2 Phi(phi) + diag(s2/vol), l_i = tau2 + nu2 phi^(J-i). */
function priceAR(Lr, vol, P) {
  const J = Lr.length;
  const K = Array.from({ length: J }, (_, i) => Array.from({ length: J }, (_, j) => P.tau2 + P.nu2 * P.phi ** Math.abs(i - j) + (i === j ? P.s2 / vol[i] : 0)));
  const z = solve(K, Lr.map((v) => v - P.m));
  let t = 0; for (let i = 0; i < J; i++) t += (P.tau2 + P.nu2 * P.phi ** (J - i)) * z[i];
  return P.m + t;
}

// ----------------------------------------------------------------------------------------------- world A'
const TREAT = ['cl', 'exact', 'ar0', 'ar', 'arTrue', 'arExact'];
const LABEL = { cl: 'CL w·p, exchangeable', exact: 'CL as exact', ar0: 'AR fit, phi := 0', ar: 'AR fit, phi-hat (T7)', arTrue: 'AR fit, true phi', arExact: 'AR params, as exact' };

function simulate(cfg) {
  const { pat, kappa, nu, phi, R, draws, seed } = cfg, p = PAT[pat], J = p.length, tau = 0.1, tau2 = tau * tau, s2 = kappa * tau2, m = 1;
  const P = p.slice().reverse(), y = P.map((v, a) => v - (a ? P[a - 1] : 0)), r = rng(seed);
  const truth = { phi, nu2: nu * nu, s2, tau2, m };
  const age = Array.from({ length: J }, (_, s) => J - 1 - s), w = Array.from({ length: R }, () => new Array(J).fill(1));
  const mk = () => Object.fromEntries(['oracle', ...TREAT].map((t) => [t, new Float64Array(draws)]));
  const mseD = { known: mk(), fit: mk() }, diag = { phi: [], nu2: [], s2: [], tau2: [] };
  for (let d = 0; d < draws; d++) {
    const Y = [], C = [], x = [];
    for (let i = 0; i < R; i++) {
      const th = m + tau * r.n(); let dl = nu * r.n();
      const rows = [], xr = [];
      for (let s = 0; s < J; s++) {
        if (s > 0) dl = phi * dl + Math.sqrt(1 - phi * phi) * nu * r.n();
        const Uu = th + dl, row = []; let c = 0;
        for (let a = 0; a <= age[s]; a++) { c += Uu * y[a] + Math.sqrt(s2 * y[a]) * r.n(); row.push(c); }
        rows.push(row); xr.push(c);
      }
      dl = phi * dl + Math.sqrt(1 - phi * phi) * nu * r.n();
      Y.push(th + dl); C.push(rows); x.push(xr);
    }
    const score = (md, name, prices) => { let e = 0; for (let i = 0; i < R; i++) e += (prices[i] - Y[i]) ** 2; mseD[md][name][d] = e / R; };
    // known parameters, true pattern
    {
      const L = x.map((row) => row.map((v, s) => v / p[s]));
      const tr = treatments(x, Array.from({ length: R }, () => p), w, { nu2: nu * nu, s2, tau2, m }, m);
      score('known', 'oracle', L.map((Lr) => priceAR(Lr, p, truth)));
      score('known', 'cl', tr.out.cl); score('known', 'exact', tr.out.exact);
      score('known', 'ar0', L.map((Lr) => priceAR(Lr, p, { ...truth, phi: 0 })));
      score('known', 'ar', L.map((Lr) => priceAR(Lr, p, truth))); score('known', 'arTrue', L.map((Lr) => priceAR(Lr, p, truth)));
      score('known', 'arExact', L.map((Lr) => priceAR(Lr, new Array(J).fill(1), truth)));
    }
    // fitted: pooled chain-ladder pattern, parameters from the triangles
    {
      const flat = [], fa = []; for (let i = 0; i < R; i++) for (let s = 0; s < J; s++) { flat.push(C[i][s]); fa.push(age[s]); }
      const Pp = chainPattern(flat, fa, p[0], J), php = age.map((a) => Pp[a]);
      const L = x.map((row) => row.map((v, s) => v / php[s])), V = L.map(() => php);
      const tr = treatments(x, Array.from({ length: R }, () => php), w, null, m);
      const Fa = fitAR(L, V, null), F0 = fitAR(L, V, 0), Ft = fitAR(L, V, phi);
      score('fit', 'oracle', L.map((Lr, i) => priceAR(x[i].map((v, s) => v / p[s]), p, truth)));
      score('fit', 'cl', tr.out.cl); score('fit', 'exact', tr.out.exact);
      score('fit', 'ar0', L.map((Lr) => priceAR(Lr, php, F0)));
      score('fit', 'ar', L.map((Lr) => priceAR(Lr, php, Fa)));
      score('fit', 'arTrue', L.map((Lr) => priceAR(Lr, php, Ft)));
      score('fit', 'arExact', L.map((Lr) => priceAR(Lr, new Array(J).fill(1), Fa)));
      diag.phi.push(Fa.phi); diag.nu2.push(Fa.nu2); diag.s2.push(Fa.s2); diag.tau2.push(Fa.tau2);
    }
  }
  return { mseD, diag, p, kappa, nu, phi, R, draws, pat };
}

function ratio(t, b) {
  const mt = mean(t), mb = mean(b), n = t.length; let v = 0;
  for (let i = 0; i < n; i++) { const dd = t[i] - (mt / mb) * b[i]; v += dd * dd; }
  return { r: mt / mb, se: Math.sqrt(v / (n - 1) / n) / mb };
}

function reportSim(res) {
  const { mseD, diag, p, kappa, nu, phi, R, draws, pat } = res, cf = closedAR(p, kappa, nu / 0.1, phi);
  const base = mseD.known.oracle;
  console.log(`\n== ${pat} | kappa ${kappa} | phi ${phi} | nu ${nu} | R ${R} | ${draws} draws | oracle MSE ${(mean(base) * 1e3).toFixed(3)}e-3 (closed form ${(cf.best * 1e-2 * 1e3).toFixed(3)}e-3) ==`);
  console.log('treatment               | closed  known (se)    fit (se)');
  for (const t of TREAT) {
    const k = ratio(mseD.known[t], base), f = ratio(mseD.fit[t], base);
    const c = t === 'cl' ? cf.cl : t === 'exact' ? cf.exact : NaN;
    console.log(`${LABEL[t].padEnd(24)}| ${f2(c).padStart(5)}   ${f2(k.r)} (${k.se.toFixed(2)})   ${f2(f.r)} (${f.se.toFixed(2)})`);
  }
  console.log(`fit: phi-hat median ${median(diag.phi).toFixed(2)} (true ${phi}), mean ${mean(diag.phi).toFixed(2)}; nu2-hat/nu2 median ${median(diag.nu2.map((v) => v / (nu * nu))).toFixed(2)}; s2-hat/s2 median ${median(diag.s2.map((v) => v / (kappa * 1e-2))).toFixed(2)}; tau2-hat = 0 in ${(100 * diag.tau2.filter((v) => v === 0).length / draws).toFixed(0)}%`);
  return res;
}

// ----------------------------------------------------------------------------------------------- world B: CAS hold-out
const CT = ['cl', 'exact', 'ar0', 'ar', 'arExact', 'calMean', 'calLast0', 'calLast', 'calTrend'];
const CL = { cl: 'CL w·p excheng.', exact: 'CL as exact', ar0: 'AR fit phi:=0', ar: 'AR phi-hat (T7)', arExact: 'AR as exact', calMean: 'AR on L-g, +0', calLast0: 'phi:=0 on L-g,+g last', calLast: 'AR on L-g, +g last', calTrend: 'AR on L-g, +g trend' };
function casHoldout(ds, measure, Lf, cuts, verbose) {
  const cos = DS.usable(ds), acc = Object.fromEntries(CT.map((t) => [t, []])), rows = [];
  for (const c of cuts) {
    const use = [];
    for (const co of cos) {
      let ok = co.prem.slice(0, c + 1).every((v) => v > 0) && co[measure][c][Lf - 1] > 0;
      for (let s = 0; s < c && ok; s++) for (let a = 0; a <= Math.min(c - 1 - s, Lf - 1); a++) if (!(co[measure][s][a] > 0)) ok = false;
      if (ok) use.push(co);
    }
    const ages = Array.from({ length: c }, (_, s) => Math.min(c - 1 - s, Lf - 1));
    const flat = [], fa = []; for (const co of use) for (let s = 0; s < c; s++) { flat.push(co[measure][s].slice(0, Lf)); fa.push(ages[s]); }
    const Pp = chainPattern(flat, fa, 1, Lf), ph = ages.map((a) => Pp[a]);
    const x = use.map((co) => ages.map((a, s) => co[measure][s][a])), w = use.map((co) => co.prem.slice(0, c));
    const tr = treatments(x, use.map(() => ph), w, null, null);
    const L = x.map((row, i) => row.map((v, s) => v / (w[i][s] * ph[s]))), V = w.map((row) => row.map((v, s) => v * ph[s]));
    const Fa = fitAR(L, V, null), F0 = fitAR(L, V, 0);
    // market factor g_s: volume-weighted cross-section mean of the ultimates' loss ratios, centred
    const gm = Array.from({ length: c }, (_, s) => { let a = 0, b = 0; for (let i = 0; i < use.length; i++) { a += V[i][s] * L[i][s]; b += V[i][s]; } return a / b; }), gbar = mean(gm), g = gm.map((v) => v - gbar);
    const Lt = L.map((row) => row.map((v, s) => v - g[s])), Fc = fitAR(Lt, V, null), Fc0 = fitAR(Lt, V, 0);
    const xs = Array.from({ length: c }, (_, s) => s), xb = mean(xs); let sxy = 0, sxx = 0; for (let s = 0; s < c; s++) { sxy += (s - xb) * (g[s] - mean(g)); sxx += (s - xb) ** 2; }
    const slope = sxy / sxx, gTrend = mean(g) + slope * (c - xb), gLast = g[c - 1];
    const prices = {
      cl: tr.out.cl, exact: tr.out.exact,
      ar0: L.map((Lr, i) => priceAR(Lr, V[i], F0)), ar: L.map((Lr, i) => priceAR(Lr, V[i], Fa)),
      arExact: L.map((Lr, i) => priceAR(Lr, w[i], Fa)),
      calMean: Lt.map((Lr, i) => priceAR(Lr, V[i], Fc)), calLast0: Lt.map((Lr, i) => priceAR(Lr, V[i], Fc0) + gLast), calLast: Lt.map((Lr, i) => priceAR(Lr, V[i], Fc) + gLast), calTrend: Lt.map((Lr, i) => priceAR(Lr, V[i], Fc) + gTrend),
    };
    const target = use.map((co) => co[measure][c][Lf - 1] / co.prem[c]), wt = use.map((co) => co.prem[c]), wsum = wt.reduce((a, b) => a + b, 0);
    const err = Object.fromEntries(CT.map((t) => [t, prices[t].map((v, i) => (v - target[i]) ** 2)]));
    const wm = (e) => e.reduce((t, v, i) => t + wt[i] * v, 0) / wsum;
    const bias = Object.fromEntries(CT.map((t) => [t, prices[t].reduce((a, v, i) => a + wt[i] * (v - target[i]), 0) / wsum]));
    const pair = (t, b) => { const d = err[t].map((v, i) => v - err[b][i]), D = wm(d); let v = 0; for (let i = 0; i < d.length; i++) v += (wt[i] / wsum) ** 2 * (d[i] - D) ** 2; return { D, se: Math.sqrt(v) }; };
    rows.push({ c, n: use.length, p1: ph[c - 1], Fa, F0, Fc, g, gLast, gTrend, tgtMkt: (() => { let a = 0; for (let i = 0; i < use.length; i++) a += wt[i] * target[i]; return a / wsum; })(),
      mse: Object.fromEntries(CT.map((t) => [t, wm(err[t])])), bias, pairCl: Object.fromEntries(CT.map((t) => [t, pair(t, 'cl')])), pairEx: Object.fromEntries(CT.map((t) => [t, pair(t, 'exact')])) });
    use.forEach((_, i) => { for (const t of CT) acc[t].push({ e: err[t][i], wgt: wt[i] / wsum / cuts.length, cl: err.cl[i], ex: err.exact[i] }); });
  }
  console.log(`\n== CAS workers' comp, ${DS.MEASURES[measure].toLowerCase()}, ultimate := lag ${Lf}; price accident year c+1 from years 1..c; premium-weighted MSE x 1e3 ==`);
  console.log('c  n   p-hat(new) phi-hat nu-hat   s2-hat  | ' + CT.map((t) => CL[t].slice(0, 15).padEnd(15)).join(' '));
  for (const r of rows) console.log(`${r.c}  ${String(r.n).padStart(2)}   ${r.p1.toFixed(2).padStart(6)}    ${r.Fa.phi.toFixed(2)}   ${Math.sqrt(r.Fa.nu2).toFixed(3)}  ${r.Fa.s2.toExponential(1)} | ` + CT.map((t) => (r.mse[t] * 1e3).toFixed(2).padStart(15)).join(' '));
  console.log('by cut: market level g (centred, loss-ratio units x1e2) of years 1..c, forecast g_last / g_trend, and the premium-weighted mean TARGET minus the grand mean m (the market shock to be forecast):');
  for (const r of rows) console.log(`${r.c}  g = [${r.g.map((v) => (100 * v).toFixed(1)).join(' ')}]  last ${(100 * r.gLast).toFixed(1)}  trend ${(100 * r.gTrend).toFixed(1)}  next-year market level above m ${(100 * (r.tgtMkt - r.Fa.m)).toFixed(1)}  (phi-hat on L-g ${r.Fc.phi.toFixed(2)}, nu-hat ${Math.sqrt(r.Fc.nu2).toFixed(3)})`);
  console.log('bias^2 share of the MSE (the premium-weighted mean error across companies, squared, / MSE), by cut:');
  for (const r of rows) console.log(`${r.c}  ` + ['cl', 'ar', 'calLast0', 'calLast'].map((t) => `${CL[t].slice(0, 12)} bias ${(100 * r.bias[t]).toFixed(1)}pp share ${(100 * r.bias[t] ** 2 / r.mse[t]).toFixed(0)}%`).join('   '));
  const tot = {};
  for (const t of CT) { let mse = 0, Dc = 0, De = 0; for (const q of acc[t]) { mse += q.wgt * q.e; Dc += q.wgt * (q.e - q.cl); De += q.wgt * (q.e - q.ex); } let vc = 0, ve = 0; for (const q of acc[t]) { vc += q.wgt ** 2 * (q.e - q.cl - Dc) ** 2; ve += q.wgt ** 2 * (q.e - q.ex - De) ** 2; } tot[t] = { mse, Dc, sc: Math.sqrt(vc) * Math.sqrt(cuts.length), De, se: Math.sqrt(ve) * Math.sqrt(cuts.length) }; }
  console.log('all cuts (equal weight per cut): MSE x1e3, difference to CL w·p (± paired se), difference to CL as exact (± paired se):');
  for (const t of CT) console.log(`  ${CL[t].padEnd(20)} ${(tot[t].mse * 1e3).toFixed(2).padStart(6)}   vs CL ${(tot[t].Dc * 1e3).toFixed(2).padStart(6)} ± ${(tot[t].sc * 1e3).toFixed(2)}   vs exact ${(tot[t].De * 1e3).toFixed(2).padStart(6)} ± ${(tot[t].se * 1e3).toFixed(2)}`);
  return { rows, tot };
}

// ----------------------------------------------------------------------------------------------- main
module.exports = { fitAR, priceAR };
if (require.main !== module) return;
const draws = +(process.argv[2] || 1000);
console.log('S138: persistent accident-year effects, fitted year-persistence in the Core BLUP. Ratios = MSE of the price of the NEXT year\'s level Theta + delta_next / MSE of the oracle (true phi, nu2, s2, tau2, m, true pattern); closed = closedAR of S137 (exchangeable-assumption prices against the BLUP that knows phi).');
console.log('Treatments: ' + TREAT.map((t) => `${t} = ${LABEL[t]}`).join('; ') + '.');
console.log('\n######## (1) Monte Carlo, R = 20 portfolios, nu = 0.15 (1.5 tau), AR(1) year effects ########');
let seed = 500;
for (const pat of ['incurred 10', 'paid 10', 'paid 3']) for (const kappa of [1, 3, 10]) for (const phi of [0, 0.5, 0.9]) reportSim(simulate({ pat, kappa, nu: 0.15, phi, R: 20, draws, seed: seed++ }));
console.log('\n######## (2) CAS Schedule P workers\' comp hold-out ########');
const ds = DS.casParse(fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8'));
for (const measure of ['paid', 'incur']) { casHoldout(ds, measure, 6, [6, 7, 8, 9]); casHoldout(ds, measure, 8, [8, 9]); }
