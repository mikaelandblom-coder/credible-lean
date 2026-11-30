// S104: the price of fitted layer moments on real data (Finding 61). Wisconsin LGPIF via lgpif-layers.js (S93).
// "Truth" = the full-data fit (years-based Ŝ, Λ̂ projected to PSD). Entity bootstrap (resample the 1,227 entities
// with their five years, refit Ŝ*, Λ̂*, project to PSD) gives the sampling spread of the fitted moments around it.
// For each entity j (volume vⱼ = its five-year coverage) and each fit Z, the exact extra MSE for the total premium
// is vᵀGⱼv, v = (Z − Zⱼ*)ᵀ1, Gⱼ = Λ + S/vⱼ (Layers.excess_eq). Reported coverage-weighted, in % of the truth's floor
// 1ᵀ(Λ − Zⱼ*Λ)1. Fits: matrix Z = Λ*(Λ* + S*/vⱼ)⁻¹, split diag(λ*ₖ/(λ*ₖ + s*ₖₖ/vⱼ)), unsplit z on the total
// (1ᵀΛ*1, 1ᵀS*1) times I. Also Finding 61's decomposition at the truth's diagonal (λ = diag Λ, s = diag S/vⱼ):
// Dᵢₖ = ((1 − zᵢ)ΔΛᵢₖ − zᵢΔSᵢₖ/vⱼ)/gₖ, matrix − split = Σₖ gₖ(oₖ² + 2Dₖₖoₖ) for the total, split into the
// fitted-zeros part E Σ gₖoₖ² and the cross part E Σ 2gₖDₖₖoₖ. Both for layers and for size bands.
// Run: node studies/runs/lgpif-layer-price.js [B=400]
'use strict';
const D = require('./lgpif-layers.js');
const { ids, J, w, loss, lossB, T, L, sum, zeros, add, scale, mul, mv, inv, psd, mbs } = D;
const B = +(process.argv[2] || 400);
let seed = 104;
// mulberry32 (the earlier LCG overflowed double precision and gave a poorly mixed bootstrap; fixed for S105)
const rnd = () => { seed = (seed + 0x6D2B79F5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const ones = Array(L).fill(1);
const tr = (A) => A[0].map((_, i) => A.map((r) => r[i]));
const sub = (A, B2) => add(A, B2, -1);
const quad = (v, G) => sum(v.map((x, i) => x * sum(G[i].map((g, k) => g * v[k]))));

function run(name, lossArr) {
  const X = ids.map((_, j) => [...Array(T).keys()].map((t) => (w[j][t] > 0 ? lossArr[j][t].map((x) => x / w[j][t]) : Array(L).fill(0))));
  const fit = (sel) => { const M = mbs(sel.map((j) => X[j]), sel.map((j) => w[j]), null); return { S: M.S, Lam: M.Lam }; };
  const all = [...Array(J).keys()];
  const truth = fit(all);
  const vj = ids.map((_, j) => sum(w[j]));
  const act = all.filter((j) => vj[j] > 0);
  const W = sum(act.map((j) => vj[j]));
  const G = (Lam, S, v) => add(Lam, scale(S, 1 / v));
  const Zm = (Lam, S, v) => mul(Lam, inv(G(Lam, S, v)));
  const Zs = (Lam, S, v) => Lam.map((r, i) => r.map((_, k) => (i === k && Lam[i][i] > 0 ? Lam[i][i] / (Lam[i][i] + S[i][i] / v) : 0)));
  const Zu = (Lam, S, v) => { const l = sum(mv(Lam, ones)), s = sum(mv(S, ones)); const z = l > 0 ? l / (l + s / v) : 0; return Lam.map((r, i) => r.map((_, k) => (i === k ? z : 0))); };
  const pre = act.map((j) => { const Gj = G(truth.Lam, truth.S, vj[j]), Zt = Zm(truth.Lam, truth.S, vj[j]);
    const floor = sum(mv(sub(truth.Lam, mul(Zt, truth.Lam)), ones)); return { j, Gj, Zt, floor }; });
  const exc = (Z, p) => { const v = mv(tr(sub(Z, p.Zt)), ones); return quad(v, p.Gj); };
  const wavg = (f) => sum(pre.map((p) => vj[p.j] * f(p))) / W;
  const floor = wavg((p) => p.floor);
  // known-moment losses of the restricted blends (bias only)
  const biasS = wavg((p) => exc(Zs(truth.Lam, truth.S, vj[p.j]), p)), biasU = wavg((p) => exc(Zu(truth.Lam, truth.S, vj[p.j]), p));
  const acc = { m: [], s: [], u: [], zeros: [], cross: [] };
  const lamD = truth.Lam.map((r, i) => r[i]), sD = truth.S.map((r, i) => r[i]);
  for (let b = 0; b < B; b++) {
    const sel = all.map(() => Math.floor(rnd() * J));
    const f = fit(sel);
    acc.m.push(wavg((p) => exc(Zm(f.Lam, f.S, vj[p.j]), p)));
    acc.s.push(wavg((p) => exc(Zs(f.Lam, f.S, vj[p.j]), p)));
    acc.u.push(wavg((p) => exc(Zu(f.Lam, f.S, vj[p.j]), p)));
    const dL = sub(f.Lam, truth.Lam), dS = sub(f.S, truth.S);
    let zs = 0, cr = 0;
    for (const p of pre) {
      const v = vj[p.j], g = lamD.map((l, k) => l + sD[k] / v), z = lamD.map((l, k) => (g[k] > 0 ? l / g[k] : 0));
      const Dm = lamD.map((_, i) => lamD.map((__, k) => ((1 - z[i]) * dL[i][k] - z[i] * dS[i][k] / v) / g[k]));
      let a = 0, c = 0;
      for (let k = 0; k < L; k++) { const o = sum(Dm.map((r, i) => (i === k ? 0 : r[k]))); a += g[k] * o * o; c += 2 * g[k] * Dm[k][k] * o; }
      zs += v * a; cr += v * c;
    }
    acc.zeros.push(zs / W); acc.cross.push(cr / W);
  }
  const ms = (a) => { const m = sum(a) / a.length, sd = Math.sqrt(sum(a.map((x) => (x - m) ** 2)) / (a.length - 1)); return [m, sd / Math.sqrt(a.length)]; };
  const pc = (x) => (100 * x / floor).toFixed(2);
  const f2 = ([m, se]) => `${pc(m)} ± ${pc(se)}`;
  const diff = (a, c) => ms(a.map((x, i) => x - c[i]));
  console.log(`\n== ${name} (${B} entity-bootstrap refits; % of the truth's floor, coverage-weighted)`);
  console.log(`truth: diag Λ ${lamD.map((x) => x.toPrecision(3)).join(' / ')}, diag S ${sD.map((x) => x.toPrecision(3)).join(' / ')}; noise corr 12 ${(truth.S[0][1] / Math.sqrt(sD[0] * sD[1])).toFixed(3)}, 13 ${(truth.S[0][2] / Math.sqrt(sD[0] * sD[2])).toFixed(3)}, 23 ${(truth.S[1][2] / Math.sqrt(sD[1] * sD[2])).toFixed(3)}`);
  const cL = (a, b) => (lamD[a] > 0 && lamD[b] > 0 ? (truth.Lam[a][b] / Math.sqrt(lamD[a] * lamD[b])).toFixed(3) : 'n/a');
  console.log(`truth Λ corr 12 ${cL(0, 1)}, 13 ${cL(0, 2)}, 23 ${cL(1, 2)}`);
  console.log(`known moments, loss of the restricted blends: split ${pc(biasS)}, unsplit ${pc(biasU)}`);
  console.log(`fitted, extra MSE over Z*: matrix ${f2(ms(acc.m))}, split ${f2(ms(acc.s))}, unsplit ${f2(ms(acc.u))}`);
  console.log(`paired: matrix − split ${f2(diff(acc.m, acc.s))}, matrix − unsplit ${f2(diff(acc.m, acc.u))}`);
  const dms = acc.m.map((x, i) => x - acc.s[i]).sort((x, y) => x - y);
  console.log(`paired matrix − split, robust: median ${pc(dms[dms.length >> 1])}, quartiles ${pc(dms[dms.length >> 2])} / ${pc(dms[(3 * dms.length) >> 2])}, matrix better in ${(100 * dms.filter((x) => x < 0).length / dms.length).toFixed(0)}% of refits`);
  console.log(`Finding 61 at the truth's diagonal (first order): fitted zeros E Σ g o² ${f2(ms(acc.zeros))}, cross E Σ 2gDo ${f2(ms(acc.cross))}, cross/zeros ${(sum(acc.cross) / sum(acc.zeros)).toFixed(3)}`);
}
console.log(`S104: LGPIF, ${J} entities, layers/bands cut at 25k, 250k; truth = full-data fit`);
run('layers', loss);
run('size bands', lossB);
