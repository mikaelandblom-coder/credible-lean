// S136. A standard error for every ultimate, from the triangle alone, and its calibration (PLAN-ultimates U4, first half).
//
// Methods (derivation in notes/ultimate-se.md):
//   mack   Mack (1993): chain ladder, process + parameter error from the link-ratio spread sigma_a^2, Mack's covariance between years.
//   cl, bf, gb   one delta method for all three estimators of Development.estimate (CL x/p, BF with the Cape Cod prior, Benktander Z = p),
//          under an additive model of the increments X_{s,k} (Mack 2008's BF model with a random level, moments only):
//            E[X_{s,k} | U_s] = U_s y_k,  Var(X_{s,k} | U_s) = w_s s_k^2,  E U_s = rho w_s,  Var U_s = nu^2 w_s^2,  independent across years.
//          Ultimate error e_s = g_s(D) - T_s (T_s = the realized cumulative at the last development age); to first order
//            Cov(e_s, e_t) = g_s' Sigma g_t - g_s' c_t - g_t' c_s + [s = t] Var T_s,   Sigma = Cov(D), c_t = Cov(D, T_t),
//          gradients g by finite differences of the estimator in the observed increments. Process, prior (level) and parameter error
//          and the correlation between years come out of one formula. Parameters y (CL pattern), rho (Cape Cod), s_k^2 (per column,
//          leverage-corrected residuals around the year's own CL level, Mack's tail rule), nu^2 (weighted moment estimator, clipped at 0).
// Calibration: coverage of |error| <= 1 SE and <= 2 SE (normal reference 68.3% / 95.4%), and the mean of SE^2 / error^2 ratio as
// rms(error)/rms(SE)... reported as "ratio" = rms(error / SE) (1 = calibrated, > 1 = SE too small).
//   (a) the simulated Development world (app/development.js): realized ultimate = cumulative at month S-1 (future increments drawn
//       from the same model); by accident month (bands of age) and by accident year (sum of 12 months, SE from the full covariance).
//   (b) the CAS Schedule P workers' comp companies (studies/data/cas-wkcomp-lags.csv, 65 usable), cut at the latest diagonal, target
//       the lag-10 value (NOT final), incurred and paid.
// Run: node studies/runs/ultimate-se.js [draws]   (default 1000)
'use strict';
const fs = require('fs'), path = require('path');
const DV = require('../../app/development.js');
const DS = require('../../app/data-sets.js');
const E = require('../../app/engine.js');

// ------------------------------------------------------------------------------------------------ the SE methods
const METHODS = ['mack', 'macks', 'cl', 'bf', 'gb'];

/** Increments of a cumulative triangle row (seen part only). */
const incr = (row, n) => Array.from({ length: n }, (_, k) => row[k] - (k ? row[k - 1] : 0));

/** Mack (1993): sigma_a^2, MSE of each CL ultimate and the covariance between years (parameter error only across years). */
function mackSE(tri, est, smooth) {
  const S = tri.length, f = est.pattern.f, sig2 = new Array(S - 1).fill(NaN), Sk = new Array(S - 1).fill(0);
  for (let a = 0; a < S - 1; a++) {
    const n = S - 1 - a; let ss = 0;
    for (let s = 0; s < n; s++) { Sk[a] += tri[s][a]; if (tri[s][a] > 0) ss += tri[s][a] * (tri[s][a + 1] / tri[s][a] - f[a]) ** 2; }
    if (n >= 2) sig2[a] = ss / (n - 1);
  }
  if (smooth) {   // log sigma_a^2 linear in a (least squares over the columns with n >= 2 and sigma^2 > 0), fitted value everywhere
    const pts = sig2.map((v, a) => [a, v]).filter(([, v]) => v > 0);
    if (pts.length >= 2) {
      const mx = pts.reduce((t, [a]) => t + a, 0) / pts.length, my = pts.reduce((t, [, v]) => t + Math.log(v), 0) / pts.length;
      let sxy = 0, sxx = 0; for (const [a, v] of pts) { sxy += (a - mx) * (Math.log(v) - my); sxx += (a - mx) ** 2; }
      const b = sxx > 0 ? sxy / sxx : 0;
      for (let a = 0; a < S - 1; a++) sig2[a] = Math.exp(my + b * (a - mx));
    }
  }
  // Mack's tail rule for the last factor(s) with one pair.
  for (let a = 0; a < S - 1; a++) if (!Number.isFinite(sig2[a])) {
    const s1 = sig2[a - 1], s2 = sig2[a - 2];
    sig2[a] = a >= 2 && s2 > 0 ? Math.min(s1 * s1 / s2, s1, s2) : (a >= 1 ? s1 : 0);
  }
  const rows = est.rows, m = rows.length, C = Array.from({ length: m }, () => new Array(m).fill(0));
  const ult = rows.map((r) => r.cl), path = rows.map((r) => {           // projected cumulative at each age, CL path
    const a0 = S - 1 - r.s, p = [r.x]; for (let k = a0; k < S - 1; k++) p.push(p[p.length - 1] * f[k]); return p;
  });
  for (let i = 0; i < m; i++) {
    const a0 = S - 1 - rows[i].s;
    let proc = 0, par = 0;
    for (let k = a0; k < S - 1; k++) { const q = sig2[k] / (f[k] * f[k]); proc += q / path[i][k - a0]; par += q / Sk[k]; }
    C[i][i] = ult[i] * ult[i] * (proc + par);
    for (let j = 0; j < i; j++) {   // year j older (fewer factors left): common factors are year j's
      const aj = S - 1 - rows[j].s; let c = 0;
      for (let k = aj; k < S - 1; k++) c += sig2[k] / (f[k] * f[k]) / Sk[k];
      C[i][j] = C[j][i] = ult[i] * ult[j] * c;
    }
  }
  return { cov: C, sig2 };
}

/** Parameters of the additive model from the triangle: y (pattern increments), s2 per column, nu2, rho. */
function additiveFit(tri, w, est) {
  const S = tri.length, P = est.pattern.P, y = P.map((v, k) => v - (k ? P[k - 1] : 0)), rho = est.rho;
  const lev = []; for (let s = 0; s < S; s++) { const a = S - 1 - s; lev.push(tri[s][a] / P[a]); }   // year's own CL level U_s
  // s_k^2 = sigma^2 |y_k| (one scale for all columns, the GVF form of S-studies 87 / Mack 2008's variance proportional to the pattern):
  // sigma^2 from the residuals around the year's own CL level, leverage-corrected (CL is the GLS level when Var is proportional to y).
  const ymax = Math.max(...y.map(Math.abs)), ya = y.map((v) => Math.max(Math.abs(v), 1e-3 * ymax));
  let num = 0, dof = 0;
  for (let s = 0; s < S; s++) {
    const a = S - 1 - s; if (a < 1) continue;
    for (let k = 0; k <= a; k++) {
      const X = tri[s][k] - (k ? tri[s][k - 1] : 0), r = X - lev[s] * y[k];
      num += r * r / (w[s] * ya[k]); dof += 1 - Math.min(0.95, Math.max(0, ya[k] / Math.abs(P[a])));
    }
  }
  const sigma2 = dof > 0 ? num / dof : 0, s2 = ya.map((v) => sigma2 * v);
  // nu2: weighted moment estimator on the CL loss ratios L_s = U_s / w_s, Var L_s = nu2 + v_s, v_s = sum_{k<=a} s2_k / (w_s p_s^2).
  let A = 0, B = 0, Pi = 0, Pi2 = 0, PV = 0, P2V = 0;
  for (let s = 0; s < S; s++) {
    const a = S - 1 - s, p = P[a]; if (!(p > 0)) continue;
    let sk = 0; for (let k = 0; k <= a; k++) sk += s2[k];
    const L = lev[s] / w[s], v = sk / (w[s] * p * p), pi = w[s] * p;
    A += pi * (L - rho) ** 2; Pi += pi; Pi2 += pi * pi; PV += pi * v; P2V += pi * pi * v;
  }
  B = Pi - Pi2 / Pi;
  const nu2 = Math.max(0, (A - PV + P2V / Pi) / B);
  return { y, s2, sigma2, nu2, rho };
}

/** Delta-method covariance of the errors of method M ∈ {cl, bf, gb} for years s = 1..S-1 (the rows of estimate). */
function deltaCov(tri, w, est, fit, Ms) {
  const S = tri.length, rows = est.rows, m = rows.length, { y, s2, nu2 } = fit;
  // Observed increments, index (u, k), u = 0..S-1, k = 0..S-1-u.
  const cells = []; for (let u = 0; u < S; u++) for (let k = 0; k <= S - 1 - u; k++) cells.push([u, k]);
  const base = Object.fromEntries(Ms.map((M) => [M, rows.map((r) => r[M])]));
  const G = Object.fromEntries(Ms.map((M) => [M, rows.map(() => new Array(cells.length).fill(0))]));
  let scale = 0, nC = 0; for (let u = 0; u < S; u++) for (let k = 0; k <= S - 1 - u; k++) { scale += Math.abs(tri[u][k]); nC++; }
  const h = 1e-6 * Math.max(1e-12, scale / nC);
  cells.forEach(([u, k], i) => {
    const t2 = tri.map((row) => row.slice());
    for (let j = k; j <= S - 1 - u; j++) t2[u][j] += h;
    const e2 = DV.estimate(t2, w, { fitZ: false });
    for (const M of Ms) for (let r = 0; r < m; r++) G[M][r][i] = (e2.rows[r][M] - base[M][r]) / h;
  });
  // Sigma is block-diagonal by year u: nu2 w_u^2 y_k y_j + [k = j] w_u s2_k.  c_t(u,k) = [u = t](nu2 w_t^2 y_k + w_t s2_k).
  const varT = (t) => { let v = nu2 * w[t] * w[t]; for (let k = 0; k < S; k++) v += w[t] * s2[k]; return v; };
  const out = {};
  for (const M of Ms) {
    const g = G[M], C = Array.from({ length: m }, () => new Array(m).fill(0));
    // per-year projections: gy[r][u] = sum_k g y_k over year u's cells; and the index range of year u.
    const start = []; let idx = 0; for (let u = 0; u < S; u++) { start.push(idx); idx += S - u; }
    const gy = g.map((gr) => Array.from({ length: S }, (_, u) => { let a = 0; for (let k = 0; k <= S - 1 - u; k++) a += gr[start[u] + k] * y[k]; return a; }));
    const gc = g.map((gr, r) => { const t = rows[r].s; let a = 0; for (let k = 0; k <= S - 1 - t; k++) a += gr[start[t] + k] * (nu2 * w[t] * w[t] * y[k] + w[t] * s2[k]); return a; });
    for (let r = 0; r < m; r++) for (let q = 0; q <= r; q++) {
      let a = 0;
      for (let u = 0; u < S; u++) {
        a += nu2 * w[u] * w[u] * gy[r][u] * gy[q][u];
        let b = 0; for (let k = 0; k <= S - 1 - u; k++) b += g[r][start[u] + k] * g[q][start[u] + k] * s2[k];
        a += w[u] * b;
      }
      // - g_r' c_q - g_q' c_r: c_q lives on year rows[q].s only
      const t = rows[q].s, tt = rows[r].s;
      let crq = 0; for (let k = 0; k <= S - 1 - t; k++) crq += g[r][start[t] + k] * (nu2 * w[t] * w[t] * y[k] + w[t] * s2[k]);
      let cqr = 0; for (let k = 0; k <= S - 1 - tt; k++) cqr += g[q][start[tt] + k] * (nu2 * w[tt] * w[tt] * y[k] + w[tt] * s2[k]);
      a += -crq - cqr + (r === q ? varT(t) : 0);
      C[r][q] = C[q][r] = a;
    }
    void gc;
    out[M] = C;
  }
  return out;
}

/** Everything for one triangle: estimates and the error covariance of every method. */
function ultimateSE(tri, w) {
  const est = DV.estimate(tri, w, { fitZ: false });
  const fit = additiveFit(tri, w, est);
  const cov = deltaCov(tri, w, est, fit, ['cl', 'bf', 'gb']);
  cov.mack = mackSE(tri, est, false).cov;
  cov.macks = mackSE(tri, est, true).cov;
  return { est, fit, cov };
}

// ------------------------------------------------------------------------------------------------ calibration helpers
const corr = (C) => C.map((row, i) => row.map((v, j) => (C[i][i] > 0 && C[j][j] > 0 ? v / Math.sqrt(C[i][i] * C[j][j]) : 0)));
function tally() { return { n: 0, in1: 0, in2: 0, z2: 0, bad: 0 }; }
function add(t, err, se) {
  if (!(se > 0) || !Number.isFinite(err)) { t.bad++; return; }
  const z = err / se; t.n++; if (Math.abs(z) <= 1) t.in1++; if (Math.abs(z) <= 2) t.in2++; t.z2 += z * z;
}
const fmt = (t) => (t.n ? `${(100 * t.in1 / t.n).toFixed(0).padStart(3)}% ${(100 * t.in2 / t.n).toFixed(0).padStart(3)}% ${Math.sqrt(t.z2 / t.n).toFixed(2).padStart(5)}` : '    -    -     -');
const head = (lab) => `${lab.padEnd(22)}` + METHODS.map((M) => `| ${M.padEnd(4)} ±1   ±2  rms z `).join('');

// ------------------------------------------------------------------------------------------------ (a) simulated world
/** One draw of the full square (all development months 0..S-1), per cover and layer: full[c][l][s][a]. Same model as DV.draw (counts off, noiseRho 0). */
function drawAll(world, rng) {
  const { S, params } = world;
  const full = DV.COVERS.map(() => DV.LAYERS.map(() => Array.from({ length: S }, () => new Array(S).fill(0))));
  for (let s = 0; s < S; s++) for (let c = 0; c < DV.COVERS.length; c++) {
    const lvl = Math.exp(params.levelSd * rng.normal() - params.levelSd * params.levelSd / 2);
    for (let l = 0; l < DV.LAYERS.length; l++) {
      let x = 0, prev = 0;
      for (let a = 0; a < S; a++) {
        const F = 1 - Math.exp(-(a + 1) / DV.THETA[c][l]), dF = F - prev;
        x += world.w[s] * DV.RATE[c][l] * lvl * dF + params.noise * Math.sqrt(DV.RATE[c][l] * world.w[s] * dF) * rng.normal();
        prev = F; full[c][l][s][a] = x;
      }
    }
  }
  return full;
}
/** The full square of slice k of granularity gran. */
function sliceOf(all, S, gran, k) {
  const out = Array.from({ length: S }, () => new Array(S).fill(0));
  for (const [c, l] of DV.members(gran, k)) for (let s = 0; s < S; s++) for (let a = 0; a < S; a++) out[s][a] += all[c][l][s][a];
  return out;
}
const cut = (full) => full.map((row, s) => row.map((v, a) => (s + a <= full.length - 1 ? v : null)));

/** opts.parts: fit each slice of granularity parts.gran separately and add ultimates and covariances (parts independent). */
function simCase(label, over, gran, k, draws, seed, parts) {
  const world = DV.makeWorld(over), S = world.S, rng = E.rng(seed);
  const bands = [[0, 2, 'age 1-3 months'], [3, 8, 'age 4-9'], [9, S, 'age 10+']];
  const T = Object.fromEntries(METHODS.map((M) => [M, { band: bands.map(tally), year: [], all: tally() }]));
  const rhoSum = Object.fromEntries(METHODS.map((M) => [M, 0])); let rhoN = 0, nu2s = [];
  const Y = Math.ceil(S / 12);
  for (const M of METHODS) T[M].year = Array.from({ length: Y }, tally);
  const PAIRS = [[S - 2, S - 1, 'newest two months'], [S - 7, S - 6, `months ${S - 6}, ${S - 5}`], [5, 6, 'months 6, 7']];
  const pr = Object.fromEntries(METHODS.map((M) => [M, PAIRS.map(() => ({ e1: [], e2: [], mc: 0 }))]));
  for (let d = 0; d < draws; d++) {
    const all = drawAll(world, rng), full = sliceOf(all, S, gran, k);
    let R;
    try {
      if (!parts) R = ultimateSE(cut(full), world.w);
      else {   // sum of independently fitted parts: rows, ultimates and covariances add
        const Rs = parts.ks.map((kk) => ultimateSE(cut(sliceOf(all, S, parts.gran, kk)), world.w));
        R = { est: { rows: Rs[0].est.rows.map((r, i) => Object.assign({}, r, Object.fromEntries(['cl', 'bf', 'gb'].map((M) => [M, Rs.reduce((t, q) => t + q.est.rows[i][M], 0)])))) },
          fit: { nu2: Rs[0].fit.nu2 }, cov: Object.fromEntries(METHODS.map((M) => [M, Rs[0].cov[M].map((row, i) => row.map((_, j) => Rs.reduce((t, q) => t + q.cov[M][i][j], 0)))])) };
      }
    } catch (e) { continue; }
    nu2s.push(R.fit.nu2);
    const rows = R.est.rows;
    for (const M of METHODS) {
      const ult = rows.map((r) => (M.startsWith('mack') ? r.cl : r[M])), C = R.cov[M];
      rows.forEach((r, i) => {
        const err = ult[i] - full[r.s][S - 1], se = Math.sqrt(C[i][i]), age = S - 1 - r.s;
        add(T[M].all, err, se);
        add(T[M].band[bands.findIndex(([a, b]) => age >= a && age <= b)], err, se);
      });
      for (let yv = 0; yv < Y; yv++) {   // accident year = months 12y..12y+11 that are seen (month 0 complete: error 0)
        const idx = rows.map((r, i) => [r.s, i]).filter(([s]) => s >= 12 * yv && s < 12 * yv + 12).map(([, i]) => i);
        let err = 0, v = 0;
        for (const i of idx) { err += ult[i] - full[rows[i].s][S - 1]; for (const j of idx) v += C[i][j]; }
        add(T[M].year[yv], err, Math.sqrt(v));
      }
      const cr = corr(C);
      PAIRS.forEach(([s1, s2], i) => { const a = s1 - 1, b = s2 - 1; pr[M][i].e1.push(ult[a] - full[s1][S - 1]); pr[M][i].e2.push(ult[b] - full[s2][S - 1]); pr[M][i].mc += cr[a][b]; });
      // mean correlation of neighbouring months' errors (the model's, not the realized)
 let a = 0; for (let i = 1; i < rows.length; i++) a += cr[i][i - 1]; rhoSum[M] += a / (rows.length - 1);
    }
    rhoN++;
  }
  console.log(`\n--- (a) ${label}: S = ${S}, ${rhoN} draws; target the realized cumulative at month ${S}; cells: ±1 SE, ±2 SE coverage, rms z = rms(error/SE)`);
  console.log(head('accident months'));
  bands.forEach((b, i) => console.log(`${b[2].padEnd(22)}` + METHODS.map((M) => `| ${fmt(T[M].band[i])} `).join('')));
  console.log(`${'all months'.padEnd(22)}` + METHODS.map((M) => `| ${fmt(T[M].all)} `).join(''));
  for (let yv = 0; yv < Y; yv++) console.log(`${('year ' + (yv + 1) + (12 * yv + 11 >= S ? ' (part)' : '')).padEnd(22)}` + METHODS.map((M) => `| ${fmt(T[M].year[yv])} `).join(''));
  PAIRS.forEach(([, , lab], i) => console.log(`corr. of errors, ${lab}: model (mean) / realized: ` + METHODS.map((M) => `${M} ${(pr[M][i].mc / rhoN).toFixed(2)}/${pearson(pr[M][i].e1, pr[M][i].e2).toFixed(2)}`).join(', ')));
  console.log(`mean corr. of neighbouring months' errors: ` + METHODS.map((M) => `${M} ${(rhoSum[M] / rhoN).toFixed(2)}`).join(', ') + `;  nu2-hat median ${median(nu2s).toExponential(2)}, = 0 in ${(100 * nu2s.filter((x) => x === 0).length / nu2s.length).toFixed(0)}%`);
  return T;
}
function pearson(x, y) {
  const n = x.length, mx = x.reduce((a, b) => a + b, 0) / n, my = y.reduce((a, b) => a + b, 0) / n;
  let sxy = 0, sxx = 0, syy = 0; for (let i = 0; i < n; i++) { sxy += (x[i] - mx) * (y[i] - my); sxx += (x[i] - mx) ** 2; syy += (y[i] - my) ** 2; }
  return sxy / Math.sqrt(sxx * syy);
}
const median = (a) => { const v = a.slice().sort((x, y) => x - y); return v[Math.floor(v.length / 2)]; };

// ------------------------------------------------------------------------------------------------ (b) CAS companies
function casCase(measure) {
  const ds = DS.casParse(fs.readFileSync(path.join(__dirname, '../data/cas-wkcomp-lags.csv'), 'utf8'));
  const cos = DS.usable(ds), S = ds.S;
  const bands = [[0, 2, 'lag 1-3'], [3, 5, 'lag 4-6'], [6, 9, 'lag 7-9']];
  const T = Object.fromEntries(METHODS.map((M) => [M, { band: bands.map(tally), all: tally(), tot: tally() }]));
  let n = 0, skipped = 0; const reasons = {}, rhoSum = Object.fromEntries(METHODS.map((M) => [M, 0]));
  const zz = Object.fromEntries(METHODS.map((M) => [M, { a: [], b: [] }]));
  for (const c of cos) {
    const t = DS.casTriangle(ds, { company: c.code, measure });
    if (!t.tri.every((row, s) => row[0] > 0)) { skipped++; reasons.nonPositiveLag1 = (reasons.nonPositiveLag1 || 0) + 1; continue; }
    let R; try { R = ultimateSE(t.tri, t.w); } catch (e) { skipped++; reasons.throw = (reasons.throw || 0) + 1; continue; }
    const rows = R.est.rows;
    if (!rows.every((r) => METHODS.every((M) => Number.isFinite(M.startsWith('mack') ? r.cl : r[M])))) { skipped++; reasons.nonfinite = (reasons.nonfinite || 0) + 1; continue; }
    n++;
    for (const M of METHODS) {
      const ult = rows.map((r) => (M.startsWith('mack') ? r.cl : r[M])), C = R.cov[M];
      let et = 0, vt = 0;
      rows.forEach((r, i) => {
        const err = ult[i] - t.final[r.s], se = Math.sqrt(C[i][i]), age = S - 1 - r.s;
        add(T[M].all, err, se); add(T[M].band[bands.findIndex(([a, b]) => age >= a && age <= b)], err, se);
        et += err; for (let j = 0; j < rows.length; j++) vt += C[i][j];
      });
      add(T[M].tot, et, Math.sqrt(vt));
      const z = rows.map((r, i) => (ult[i] - t.final[r.s]) / Math.sqrt(C[i][i]));
      for (let i = 1; i < rows.length; i++) if (Number.isFinite(z[i]) && Number.isFinite(z[i - 1])) { zz[M].a.push(z[i - 1]); zz[M].b.push(z[i]); }
      const cr = corr(C); let a = 0; for (let i = 1; i < rows.length; i++) a += cr[i][i - 1]; rhoSum[M] += a / (rows.length - 1);
    }
  }
  console.log(`\n--- (b) CAS workers' comp, ${DS.MEASURES[measure].toLowerCase()}: ${n} companies (of ${cos.length} usable; skipped ${skipped} ${JSON.stringify(reasons)}), cut at the 1997 diagonal, target the lag-10 value`);
  console.log(head('seen lag (AY)'));
  bands.forEach((b, i) => console.log(`${b[2].padEnd(22)}` + METHODS.map((M) => `| ${fmt(T[M].band[i])} `).join('')));
  console.log(`${'all company-AYs'.padEnd(22)}` + METHODS.map((M) => `| ${fmt(T[M].all)} `).join(''));
  console.log(`${'company total (AY 2-10)'.padEnd(22)}` + METHODS.map((M) => `| ${fmt(T[M].tot)} `).join(''));
  console.log(`corr. of neighbouring years' errors, model (mean) / realized (z-scores pooled over companies and pairs): ` + METHODS.map((M) => `${M} ${(rhoSum[M] / n).toFixed(2)}/${pearson(zz[M].a, zz[M].b).toFixed(2)}`).join(', '));
  return T;
}

module.exports = { METHODS, mackSE, additiveFit, deltaCov, ultimateSE, drawAll, sliceOf };
if (require.main !== module) return;

const draws = +(process.argv[2] || 1000);
console.log('S136: ultimate ± SE, calibration. Methods: mack = Mack (1993) for CL (raw sigma_a^2, tail rule); macks = the same with log-linear smoothed sigma_a^2; cl, bf, gb = one delta method (additive model with a random level).');
console.log('Normal reference: ±1 SE 68%, ±2 SE 95%, rms z 1.00. rms z > 1: SE too small.');
simCase('default world, total', {}, 'total', 0, draws, 11);
simCase('default world, Liability (slow pattern)', {}, 'cover', 1, draws, 12);
simCase('default world, Liability · Excess (noisy, slowest)', {}, 'coverLayer', 5, draws, 13);
simCase('default world, total as the sum of the 3 covers, each fitted with its own SE', {}, 'total', 0, draws, 11, { gran: 'cover', ks: [0, 1, 2] });
simCase('default world, total, S = 36', { S: 36 }, 'total', 0, Math.max(100, Math.round(draws / 4)), 14);
simCase('no level shock (levelSd 0), total', { levelSd: 0 }, 'total', 0, draws, 15);
simCase('level-dominated (levelSd 0.4, noise 0.1), total', { levelSd: 0.4, noise: 0.1 }, 'total', 0, draws, 16);
casCase('incur');
casCase('paid');
