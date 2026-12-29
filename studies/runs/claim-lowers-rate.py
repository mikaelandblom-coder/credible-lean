#!/usr/bin/env python3
"""S265: does a real claim ever lower its own group's rate enough to matter? (notes/next-goal.md, candidate 5, round 1)

PROTOCOL (committed before the first run that shows results)
 Question. Buhlmann-Straub with its usual estimators, all from the same claims. Take away a group's largest claim and fit again. How often is the
   group's own rate then HIGHER, and by how much?
 Primary score. Share of portfolios with at least one group whose rate is at least 5 % higher without its largest claim.
 Worlds. Compound Poisson claims, lognormal sizes with mean 1 and cv 3; 1, 5 or 50 claims a cell at average volume; 10, 30 or 100 groups; 3, 5 or 10
   years; volumes with log-sd 0.8 (same volume all years); levels with log-sd 0.3; single claims uncapped, or capped at 10 times the mean: 54 worlds.
   Every portfolio counts, also those with tau2 = 0. Groups without claims are skipped.
 Replications. 1,000 portfolios per world, seed 265 (one stream per world).
 What counts against the candidate ("changes nothing an actuary would do", section 2 of the note): the primary share is below 5 % in all 27 capped worlds.
   What counts for it: at least 5 % in at least 9 of the 27. In between: it matters only in the worlds named.
 Also reported. Share with any rise, with a rise of 1 %; the largest rise; the same with the noise variance taken from the OTHER groups only (the cure
   that follows from the hand proof; the proof is for the volume-weighted average, the fit here uses the credibility-weighted one).
 Seen before. S264 parts A and B (one cell pushed up; a tiny amount added), and a reviewer's scratch runs: a real claim removed raised the rate in 2 to 7 %
   of portfolios, typically by under 1 %. So this confirms or refutes a picture already seen; the draws are new.
 Part H first checks three hand formulas on random tables: the exact slope for equal volumes, no fall when the noise variance is fixed, the limit of z.
Run: python3 studies/runs/claim-lowers-rate.py  (numpy, four processes, about a minute)
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
from multiprocessing import Pool

def parts(X, W):                                            # X (..., J, T), W (J, T)
    T = W.shape[1]; w = W.sum(1); N = w.sum(); m = (X * W).sum(-1) / w; g = (m * w).sum(-1) / N
    S = (W * (X - m[..., None])**2).sum(-1); B = (w * (m - g[..., None])**2).sum(-1)
    return w, N, N - (w**2).sum() / N, m, g, S, B

def rates(X, W, others=False):                              # own rates, credibility-weighted average
    J, T = W.shape; w, N, c, m, g, S, B = parts(X, W)
    s2 = (S.sum(-1)[..., None] - S) / ((J - 1) * (T - 1)) if others else S.sum(-1)[..., None] / (J * (T - 1)) * np.ones(J)
    t2 = np.maximum((B[..., None] - (J - 1) * s2) / c, 0)
    with np.errstate(invalid="ignore", divide="ignore"):
        k = np.where(t2 > 0, s2 / np.where(t2 > 0, t2, 1), np.inf)      # one k per group (all equal unless others)
        z = w / (w + k[..., None]); zs = z.sum(-1)                      # (..., group priced, group)
        mu = np.where(zs > 0, (z * m[..., None, :]).sum(-1) / np.where(zs > 0, zs, 1), g[..., None])
        zo = np.diagonal(z, axis1=-2, axis2=-1)
    return zo * m + (1 - zo) * mu

def world(a):
    i, lam, J, T, cap = a; rng = np.random.default_rng([265, i]); out = []; s = np.sqrt(np.log(10.)); seen = 0
    for _ in range(1000):
        W = np.exp(rng.normal(0, .8, (J, 1))) * np.ones((1, T)); th = np.exp(rng.normal(-.045, .3, (J, 1)))
        n = rng.poisson(lam * W * th); cell = np.repeat(np.arange(J * T), n.ravel()); c = np.minimum(np.exp(rng.normal(-s * s / 2, s, len(cell))), cap)
        X = np.bincount(cell, c, J * T).reshape(J, T) / (lam * W); grp = cell // T
        big = np.full(J, -1); o = np.argsort(c); big[grp[o]] = o; js = np.where(big >= 0)[0]
        Y = np.repeat(X[None], len(js), 0); q = big[js]; Y[np.arange(len(js)), js, cell[q] % T] -= c[q] / (lam * W[js, 0])
        r = []
        for oth in (False, True):
            R0 = rates(X, W, oth)[js]; R1 = np.array([rates(Y[b:b + 20], W, oth)[np.arange(len(js[b:b + 20])), js[b:b + 20]] for b in range(0, len(js), 20)], object)
            R1 = np.concatenate(list(R1)) if len(js) else np.zeros(0); r.append(np.max(R1 / R0 - 1, initial=-1))
        out.append(r)
    r = np.array(out); p = r[:, 0]; q = r[:, 1]
    return a, [100 * (p > 1e-9).mean(), 100 * (p >= .01).mean(), 100 * (p >= .05).mean(), 100 * p.max(), 100 * (q > 1e-9).mean(), 100 * (q >= .01).mean(), 100 * (q >= .05).mean()]

def hand(rng):
    def fit(X, W): J, T = W.shape; w, N, c, m, g, S, B = parts(X, W); s2 = S.sum() / (J * (T - 1)); return w, N, c, m, g, s2, B, (B - (J - 1) * s2) / c
    n = bad = fall = 0
    for _ in range(20000):
        J, T = rng.integers(3, 12), rng.integers(2, 8); W = np.ones((J, T)); X = rng.normal(1, .3, (J, 1)) + .4 * rng.standard_t(3, (J, T)); X[0, 0] += rng.exponential(5) * (rng.random() < .5)
        w, N, c, m, g, s2, B, t2 = fit(X, W)
        if t2 <= 1e-6: continue
        z = 1 - s2 * (J - 1) / B; u = (m[0] - g) * np.sqrt(T / s2); v = (X[0, 0] - m[0]) / np.sqrt(s2)
        slope = (z + (1 - z) / J - 2 * (1 - z) * (np.sqrt(T) * u * v / (J * (T - 1)) - (1 - z) * u * u / (J - 1))) / T; r = []
        for h in (1e-6, -1e-6):
            Y = X.copy(); Y[0, 0] += h; w, N, c, m, g, s2, B, t2 = fit(Y, W); zz = 1 - s2 * (J - 1) / B; r.append(g + zz * (m[0] - g))
        d = (r[0] - r[1]) / 2e-6; n += 1; bad += abs(d - slope) > 1e-4 * max(1, abs(d)); fall += slope < 0
    print(f"H1 exact slope, equal volumes: {bad} mismatches in {n} tables ({fall} with a falling rate)")
    bad = 0
    for _ in range(20000):
        J, T = rng.integers(2, 10), rng.integers(2, 6); W = np.exp(rng.normal(0, 1.5, (J, 1)) + rng.normal(0, .5, (J, T))); X = rng.normal(1, .5, (J, 1)) + .5 * rng.standard_t(3, (J, T)); s2 = 10**rng.uniform(-3, 1); r = []
        for h in (0, 10**rng.uniform(-3, 1)):
            Y = X.copy(); Y[0, 0] += h; w, N, c, m, g, _, B, _ = fit(Y, W); t = max((B - (J - 1) * s2) / c, 0); r.append(g + w[0] * t / (w[0] * t + s2) * (m[0] - g))
        bad += r[1] < r[0] - 1e-9
    print(f"H2 noise variance fixed, volume-weighted average, any volumes: the rate fell in {bad} of 20000 tables")
    bad = 0
    for _ in range(5000):
        J, T = rng.integers(3, 12), rng.integers(2, 7); W = np.exp(rng.normal(0, .8, (J, 1)) + rng.normal(0, .5, (J, T))); X = rng.normal(1, .3, (J, T)); X[0, 0] = 1e7
        w, N, c, m, g, s2, B, t2 = fit(X, W); a = W[0, 0] / w[0]; e = (1 - a) / (J * (T - 1)); A = (1 - w[0] / N) * a - (J - 1) * e
        z = w[0] * max(t2, 0) / (w[0] * max(t2, 0) + s2); bad += abs(z - (w[0] * A / (w[0] * A + c * e) if A > 0 else 0)) > 1e-4
    print(f"H3 limit of z for one huge year, any volumes: {bad} mismatches in 5000 tables")

if __name__ == "__main__":
    hand(np.random.default_rng([265, 999]))
    jobs = [(i, *a) for i, a in enumerate((l, J, T, cap) for cap in (10., np.inf) for l in (1, 5, 50) for J in (10, 30, 100) for T in (3, 5, 10))]
    with Pool(4) as p: res = p.map(world, jobs, chunksize=1)
    print("Share of 1,000 portfolios (%) in which some group's rate is higher without its largest claim")
    print(" cap  claims groups years |   any   >=1%   >=5%  largest rise % | noise from the others: any  >=1%  >=5%")
    for (i, l, J, T, cap), r in res: print(f"{cap:4.0f} {l:7d} {J:6d} {T:5d} | {r[0]:5.1f} {r[1]:6.1f} {r[2]:6.1f} {r[3]:10.1f}      | {r[4]:26.1f} {r[5]:5.1f} {r[6]:5.1f}")
    for cap in (10., np.inf):
        v = [r[2] for a, r in res if a[4] == cap]; print(f"cap {cap:.0f}: primary share at least 5 % in {sum(x >= 5 for x in v)} of 27 worlds, largest {max(v):.1f} %")
