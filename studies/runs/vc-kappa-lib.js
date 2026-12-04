// The variance blend with a volume-aware noise (S89; PLAN "The variance blend's root issue").
// Bühlmann one level up: the statistic is σ̂ⱼ² = Σₜ wⱼₜ rⱼₜ²/(nⱼ − 1), the class parameters (σⱼ², κⱼ) are
// exchangeable, with σⱼ² the noise variance per unit volume and κⱼ the fourth cumulant per unit volume of a
// cell: Var Xⱼₜ = σⱼ²/wⱼₜ, κ₄(Xⱼₜ) = κⱼ/wⱼₜ³ (the compound-Poisson profile: a cell of volume w is a sum of
// claims from w independent units). Then, exactly (VcW.variance_sigHat, with G the form of σ̂ⱼ²),
//   Var(σ̂ⱼ² | σⱼ², κⱼ) = Aⱼ σⱼ⁴ + Cⱼ κⱼ,  Aⱼ = 2 Σₛᵣ Gₛᵣ²/(wₛwᵣ),  Cⱼ = Σₜ Gₜₜ²/wₜ³
// (equal volumes: Aⱼ = 2/(n − 1), Cⱼ = 1/(n w)). Credibility for σⱼ²: ζⱼ = β²/(β² + Wⱼ) with
//   Wⱼ = E Var(σ̂ⱼ² | ·) = Aⱼ(σ̄⁴ + β²) + Cⱼ κ̄,
// σ̄² = E σⱼ², β² = Var σⱼ², κ̄ = E κⱼ. Moment equations: E σ̂ⱼ² = σ̄², E(σ̂ⱼ² − σ̄²)² = β²(1 + Aⱼ) + Aⱼσ̄⁴ + Cⱼκ̄,
// linear in (β², κ̄): a weighted regression of the squared deviations on (1 + Aⱼ, Cⱼ) across classes, weights
// 1/(β² + Wⱼ)², iterated; σ̄² weighted by 1/(β² + Wⱼ). Truncation at 0 as for τ² (eq. (40)). No floors, no
// rule for zero classes: a small class has a large Cⱼ, so a small ζⱼ whatever its own σ̂ⱼ².
// Variant 'rel': target gⱼ = φ̂·rⱼ (rⱼ the BS rate; σ² ∝ μ is the compound-Poisson variance function with a
// common severity, p = 1), σⱼ² = gⱼθⱼ, E θ = 1, Var θ = b, E κⱼ = s·gⱼ; the same regression on σ̂ⱼ²/gⱼ.
// Compared with corrBS (own-data Wⱼ) and S88's model Wⱼ, on workers' comp held out and in simulated
// compound-Poisson worlds. Library of studies/runs/vc-kappa.js (S89).
'use strict';
const fs = require('fs'), path = require('path');
const E = require('../../app/engine.js');
const sum = (a) => a.reduce((s, x) => s + x, 0);
const q = (a, p) => { const s = [...a].sort((x, y) => x - y); return s[Math.min(s.length - 1, Math.floor(p * s.length))]; };
const qs = (a, d = 2) => [0, 0.1, 0.5, 0.9, 1].map((p) => q(a, p).toFixed(d)).join(' / ');

/** σ̂² of one class and its exact coefficients A, C (years with w = 0 dropped). */
function classStats(x, w) {
  const idx = w.map((v, t) => t).filter((t) => w[t] > 0), n = idx.length, ws = idx.map((t) => w[t]), xs = idx.map((t) => x[t]);
  const W = sum(ws), a = ws.map((v) => v / W), m = sum(xs.map((v, i) => a[i] * v));
  const s2 = n > 1 ? sum(xs.map((v, i) => ws[i] * (v - m) ** 2)) / (n - 1) : NaN;
  // G = Mᵀ D M/(n − 1), M = I − 1aᵀ: G_sr = Σₜ wₜ (δₜₛ − aₛ)(δₜᵣ − aᵣ)/(n − 1)
  const G = (s, r) => (ws[s] * (s === r ? 1 : 0) - ws[s] * a[r] - ws[r] * a[s] + W * a[s] * a[r]) / (n - 1);
  let A = 0, C = 0;
  for (let s = 0; s < n; s++) { C += G(s, s) ** 2 / ws[s] ** 3; for (let r = 0; r < n; r++) A += 2 * G(s, r) ** 2 / (ws[s] * ws[r]); }
  return { s2, A, C, n };
}

/** The moment fit: own σ̂ⱼ², target gⱼ (falsy: one σ̄²; true: φ̂·BS rate; a function data ↦ g: that target), returns σ̃ⱼ², ζⱼ, β², κ̄. */
function kappaFit(data, rel, opts) {   // opts.meanLevel: σ̄² held at the plain mean of the σ̂ⱼ² (the app's default, as BS)
  const st = data.X.map((x, j) => classStats(x, data.w[j])), J = st.length;
  const ok = st.map((s, j) => j).filter((j) => st[j].n > 1);
  let g = st.map(() => 1), phi = 1;
  if (typeof rel === 'function') { g = rel(data); phi = NaN; }
  else if (rel) { const r = E.fitBS(data).rates, wt = data.w.map(sum); phi = sum(ok.map((j) => wt[j] * st[j].s2)) / sum(ok.map((j) => wt[j] * r[j])); g = r.map((x) => phi * x); }
  // relative statistics yⱼ = σ̂ⱼ²/gⱼ: E yⱼ = c (c = σ̄² absolute, 1 relative), Var = b(1 + Aⱼ) + Aⱼc² + Cⱼκ/gⱼ
  const y = st.map((s, j) => s.s2 / g[j]), Cg = st.map((s, j) => s.C / g[j]);
  let b = 0, kap = 0, c = rel ? 1 : sum(ok.map((j) => y[j])) / ok.length, Wv = st.map((s) => s.A * c * c);
  for (let it = 0; it < 50; it++) {
    const pi = ok.map((j) => 1 / Math.max(b + Wv[j], 1e-300));
    if (!rel && !(opts && opts.meanLevel)) c = sum(ok.map((j, i) => pi[i] * y[j])) / sum(pi);
    // weighted LS of dⱼ = (yⱼ − c)² − Aⱼc² on [1 + Aⱼ, Cgⱼ], weights πⱼ²
    let s11 = 0, s12 = 0, s22 = 0, t1 = 0, t2 = 0;
    ok.forEach((j, i) => {
      const w2 = pi[i] * pi[i], d = (y[j] - c) ** 2 - st[j].A * c * c, x1 = 1 + st[j].A, x2 = Cg[j];
      s11 += w2 * x1 * x1; s12 += w2 * x1 * x2; s22 += w2 * x2 * x2; t1 += w2 * x1 * d; t2 += w2 * x2 * d;
    });
    const det = s11 * s22 - s12 * s12;
    let nb = (s22 * t1 - s12 * t2) / det, nk = (s11 * t2 - s12 * t1) / det;
    if (nk < 0) { nk = 0; nb = t1 / s11; }
    if (nb < 0) { nb = 0; nk = Math.max(0, t2 / s22); }
    const done = Math.abs(nb - b) <= 1e-10 * (1 + nb) && Math.abs(nk - kap) <= 1e-10 * (1 + nk);
    b = nb; kap = nk; Wv = st.map((s, j) => s.A * (c * c + b) + Cg[j] * kap);
    if (done) break;
  }
  const zeta = st.map((s, j) => (s.n > 1 && b > 0 ? b / (b + Wv[j]) : 0));
  const s2 = st.map((s, j) => g[j] * (zeta[j] * (s.n > 1 ? y[j] : c) + (1 - zeta[j]) * c));
  return { s2, zeta, beta2: b, kappa: kap, level: c, phi, st };
}

/**
 * The joint blend of (μⱼ, σⱼ²) from (X̄ⱼ, σ̂ⱼ²) (notes/variance-blend.md §3–4; S114). Λ = [[τ², γ], [γ, β²]],
 * noise Nⱼ = [[σ̄²/Wⱼ, κ̄₃/Wⱼ], [κ̄₃/Wⱼ, Aⱼ(σ̄⁴ + β²) + Cⱼκ̄₄]], θ̃ⱼ = θ̄ + Λ(Λ + Nⱼ)⁻¹(Sⱼ − θ̄).
 * Estimation: σ̄², β², κ̄₄ as S89's κ abs; μ̄, τ² by the moment equation E(X̄ⱼ − μ̂)² = τ² + σ̄²/Wⱼ − 1/Σπ
 * (π = 1/(τ² + σ̄²/Wⱼ), μ̂ = Σπ X̄/Σπ); (γ, κ̄₃) by the linear moment equation E[(X̄ⱼ − μ̂)(σ̂ⱼ² − σ̄²)] = γ + κ̄₃/Wⱼ,
 * weighted by 1/Var of the product, iterated; κ̄₃ ≥ 0, |γ| ≤ τβ; the off-diagonal of Nⱼ is capped to keep it positive
 * semidefinite (κ̄₄ truncated at 0 would otherwise break it). The linear predictor can leave the parameter space (σ̃ⱼ² ≤ 0, a
 * low-mean class with γ̂ > 0): that class then gets the scalar κ-abs value (B1: the scalar blend is the joint blend with
 * the X̄ coefficient 0); their count is `cut`.
 * opts.oracle = { mu, tau2, sb, beta2, gamma, k3, k4 } replaces the estimates by known population values.
 */
function jointFit(data, opts) {
  const o = (opts && opts.oracle) || null;
  const kf = kappaFit(data, false), st = kf.st, J = st.length, { m, wt } = E.cohortMeans(data);
  const sb = o ? o.sb : kf.level, b2 = o ? o.beta2 : kf.beta2, k4 = o ? o.k4 : kf.kappa;
  const ok = st.map((s, j) => j).filter((j) => st[j].n > 1 && wt[j] > 0 && Number.isFinite(st[j].s2));
  const nz = st.map((s) => s.A * (sb * sb + b2) + s.C * k4);            // Var σ̂ⱼ², averaged over the collective
  let mu = o ? o.mu : sum(ok.map((j) => m[j])) / ok.length, tau2 = o ? o.tau2 : 0;
  if (!o) {
    for (let it = 0; it < 100; it++) {
      const pi = ok.map((j) => 1 / (tau2 + sb / wt[j])), sp = sum(pi);
      mu = sum(ok.map((j, i) => pi[i] * m[j])) / sp;
      let a = 0, d = 0;
      ok.forEach((j, i) => { a += pi[i] ** 2 * ((m[j] - mu) ** 2 - sb / wt[j] + 1 / sp); d += pi[i] ** 2; });
      const nt = Math.max(0, a / d), done = Math.abs(nt - tau2) <= 1e-10 * (1 + nt);
      tau2 = nt; if (done) break;
    }
  }
  let gam = o ? o.gamma : 0, k3 = o ? o.k3 : 0;
  const lim = Math.sqrt(tau2 * b2);
  if (!o) {
    const pr = ok.map((j) => (m[j] - mu) * (st[j].s2 - sb)), iw = ok.map((j) => 1 / wt[j]);
    for (let it = 0; it < 50; it++) {
      const w = ok.map((j, i) => 1 / Math.max((tau2 + sb / wt[j]) * (b2 + nz[j]) + (gam + k3 * iw[i]) ** 2, 1e-300));
      let s11 = 0, s12 = 0, s22 = 0, t1 = 0, t2 = 0;
      ok.forEach((j, i) => { s11 += w[i]; s12 += w[i] * iw[i]; s22 += w[i] * iw[i] ** 2; t1 += w[i] * pr[i]; t2 += w[i] * iw[i] * pr[i]; });
      const det = s11 * s22 - s12 * s12;
      let ng = (s22 * t1 - s12 * t2) / det, nk = (s11 * t2 - s12 * t1) / det;
      if (!(det > 0)) { ng = t1 / s11; nk = 0; }
      if (nk < 0) { nk = 0; ng = t1 / s11; }
      if (Math.abs(ng) > lim) { ng = Math.sign(ng) * lim; nk = Math.max(0, (t2 - ng * s12) / s22); }
      const done = Math.abs(ng - gam) <= 1e-10 * (1 + Math.abs(ng)) && Math.abs(nk - k3) <= 1e-10 * (1 + nk);
      gam = ng; k3 = nk; if (done) break;
    }
  }
  let cut = 0;
  const s2 = [], muT = [];
  for (let j = 0; j < J; j++) {
    const W = wt[j], n11 = sb / W, n22 = nz[j];
    const n12 = Math.sign(k3) * Math.min(Math.abs(k3) / W, 0.99 * Math.sqrt(n11 * n22));
    let dm = m[j] - mu, ds = Number.isFinite(st[j].s2) && st[j].n > 1 ? st[j].s2 - sb : NaN, v = NaN, mt = NaN;
    if (!(W > 0)) { s2.push(sb); muT.push(mu); continue; }
    if (Number.isFinite(ds)) {              // 2×2: Λ(Λ + N)⁻¹ d
      const a = tau2 + n11, b = gam + n12, c = b2 + n22, det = a * c - b * b;
      if (det > 0) {
        const i1 = (c * dm - b * ds) / det, i2 = (-b * dm + a * ds) / det;      // (Λ + N)⁻¹ d
        mt = mu + tau2 * i1 + gam * i2; v = sb + gam * i1 + b2 * i2;
      }
    }
    if (!Number.isFinite(v)) {              // no σ̂ⱼ² (one year) or a singular matrix: the mean alone
      const a = tau2 + n11; mt = mu + (a > 0 ? tau2 / a : 0) * dm; v = sb + (a > 0 ? gam / a : 0) * dm;
    }
    if (!(v > 0)) { v = kf.s2[j]; cut++; }
    s2.push(v); muT.push(mt);
  }
  return { s2, mu: muT, level: mu, tau2, gamma: gam, kappa3: k3, rho: lim > 0 ? gam / lim : 0, beta2: b2, kappa4: k4, sbar: sb, cut, kf };
}

// corrBS on given σ̃ⱼ² (ρ̂ by the pooled moment equation, τ̂² by the thesis estimator on Σ̂), as workerscomp-varW.js.
function blendOn(data, s2, rho0) {
  const { m, wt } = E.cohortMeans(data), J = m.length, T = data.X[0].length, sd = s2.map(Math.sqrt);
  let qn = 0, qa = 0; const S = [];
  for (let i = 0; i < J; i++) { S.push([]); for (let j = 0; j < J; j++) {
    let s = 0, qq = 0;
    for (let t = 0; t < T; t++) { const cc = Math.sqrt(data.w[i][t] * data.w[j][t]); s += cc; qq += cc * (data.X[i][t] - m[i]) * (data.X[j][t] - m[j]); }
    S[i].push(s); if (j > i) { qn += qq; qa += sd[i] * sd[j] * ((T - 2) + s * s / (wt[i] * wt[j])); }
  } }
  const rho = rho0 ? 0 : Math.min(Math.max(qn / qa, 0), 1 - 1e-9);
  const Sig = S.map((row, i) => row.map((x, j) => (i === j ? s2[i] / wt[i] : rho * sd[i] * sd[j] * x / (wt[i] * wt[j]))));
  const t2 = Math.max(E.thesisTau(m, wt, Sig).tau2, 0);
  const K = Sig.map((row, i) => row.map((x, j) => (i === j ? x + t2 : x)));
  const { b, z } = E.bestBlendWeights(K, t2);
  return { rates: E.blend(m, t2 > 0 ? z : z.map(() => 0), b).rates, z, rho };
}
function modelW(data) { // S88: Wⱼ = σ̂⁴·2/(T − 1), the same for all
  const p = E.vcEstimate(data), T = data.X[0].length, J = p.own.length, Wm = p.pooled ** 2 * 2 / (T - 1);
  const b2 = Math.max(0, sum(p.own.map((x) => (x - p.pooled) ** 2)) / (J - 1) - Wm), z = b2 > 0 ? b2 / (b2 + Wm) : 0;
  return p.own.map((x) => z * x + (1 - z) * p.pooled);
}

/** (φ̂, p̂) of σⱼ² = φ rⱼᵖ from the log-link gamma estimating equations (S91; workerscomp-varfn.js has the same code); s2 the σ̂ⱼ², r > 0, a weights. */
function powerFit(s2, r, a) {
  const ok = s2.map((v, j) => j).filter((j) => Number.isFinite(s2[j]) && r[j] > 0 && a[j] > 0), lr = r.map(Math.log);
  const phiOf = (p) => sum(ok.map((j) => a[j] * s2[j] * Math.exp(-p * lr[j]))) / sum(ok.map((j) => a[j]));
  const h = (p) => { const f = phiOf(p); return sum(ok.map((j) => a[j] * (s2[j] / (f * Math.exp(p * lr[j])) - 1) * lr[j])); };
  let lo = -2, hi = 4;
  if (h(lo) < 0 || h(hi) > 0) { const p = h(lo) < 0 ? lo : hi; return { p, phi: phiOf(p), clipped: true }; }
  for (let i = 0; i < 100; i++) { const m = (lo + hi) / 2; if (h(m) > 0) lo = m; else hi = m; }
  const p = (lo + hi) / 2;
  return { p, phi: phiOf(p), clipped: false };
}
/** The variance-function target gⱼ = φ̂ rⱼᵖ̂ at the BS rate (pFix: p held fixed, φ̂ only). info receives p, phi, clipped. */
function vfTarget(data, info, pFix) {
  const st = data.X.map((x, j) => classStats(x, data.w[j])), r = E.fitBS(data).rates.map((x) => Math.max(x, 1e-9));
  const f = pFix === undefined ? powerFit(st.map((s) => (s.n > 1 ? s.s2 : NaN)), r, st.map((s) => s.n - 1))
    : { p: pFix, phi: sum(st.map((s, j) => (s.n > 1 ? (s.n - 1) * s.s2 / Math.pow(r[j], pFix) : 0))) / sum(st.map((s) => (s.n > 1 ? s.n - 1 : 0))) };
  if (info) Object.assign(info, f);
  return r.map((x) => f.phi * Math.pow(x, f.p));
}
const FITS = {
  BS: (d) => E.fitBS(d).rates, cBS: (d) => E.fitVC(d).rates, 'pooled σ': (d) => E.fitVC(d, { pooled: true }).rates,
  'model W': (d) => blendOn(d, modelW(d)).rates, 'κ abs': (d) => blendOn(d, kappaFit(d, false).s2).rates,
  'κ rel': (d) => blendOn(d, kappaFit(d, true).s2).rates,
};
const names = Object.keys(FITS);

module.exports = { classStats, kappaFit, jointFit, blendOn, modelW, powerFit, vfTarget, FITS };
