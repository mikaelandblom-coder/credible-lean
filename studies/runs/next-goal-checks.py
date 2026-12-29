#!/usr/bin/env python3
"""S264: numbers quoted in notes/next-goal.md. EXPLORATION, no protocol: written after subagents had reported most of these numbers and after a
first run of parts A and D in scratch code; written separately from their scripts. No methods are ranked and nothing here is a claim of novelty.
 A  candidate 5: Buhlmann-Straub with its usual estimators, equal volumes, 5 years, average 1, within sd 0.5, between sd 0.3, normal. One cell of
    cohort 1 grows from its drawn value. In how many portfolios (tau2 > 0 at the start) does the cohort's own rate fall somewhere?
 B  candidate 5: compound Poisson claims, lognormal sizes (mean 1), volumes with log-sd 0.8, levels with log-sd 0.3, 5 years. In how many portfolios,
    as drawn, would one more unit of claims in some cell lower that cohort's own rate? With and without a cap on single claims.
 C  candidate 2: n equal levels, normal noise, merged into K groups by least squares: true error around the chosen groups' own means over the stated K sigma2.
 D  candidate 7: level next year; the best plain average of the last n years with the best z against the best linear rule, both with known moments.
    Largest ratio found by random search (so a lower bound of the maximum): one fading drift (AR(1)); up to three added; volumes within a factor 3.
 E  candidate 8: weights by age when the new rate is z (five-year average) + (1 - z) (current rate), z = 0.3.
 F  candidate 11: relative excess of the total with z = N/(N + K), complement right; exact sums, N Poisson(n), and N negative binomial (levels gamma
    with relative variance 1/K, the case in which K is the right constant).
 G  candidate 4: b_k = z_k e_k + (1 - z_k) m_k falls for every falling e >= 0 iff z_k and (1 - z_k) m_k fall: 20,000 random cases, two to five layers.
Run: python3 studies/runs/next-goal-checks.py  (numpy, under a minute)
"""
import numpy as np

def rate(X, W):                                             # X (..., J, T), W (J, T): rates and tau2
    J, T = W.shape; w = W.sum(1); tot = w.sum(); m = (X * W).sum(-1) / w; g = (m * w).sum(-1) / tot
    s2 = (W * (X - m[..., None])**2).sum((-1, -2)) / (J * (T - 1))
    t2 = np.maximum(((w * (m - g[..., None])**2).sum(-1) - (J - 1) * s2) / (tot - (w**2).sum() / tot), 0)
    z = w * t2[..., None] / (w * t2[..., None] + s2[..., None]); zs = z.sum(-1)
    mu = np.where(zs > 0, (z * m).sum(-1) / np.where(zs > 0, zs, 1), g)
    return z * m + (1 - z) * mu[..., None], t2

rng = np.random.default_rng(264)
print("A  one cell grows: own rate falls somewhere")
for J in (10, 30, 100):
    n = 0; P = []
    for _ in range(200):
        X = 1 + .3 * rng.normal(size=(J, 1)) + .5 * rng.normal(size=(J, 5)); W = np.ones((J, 5))
        if rate(X, W)[1] == 0: continue
        n += 1; xs = np.linspace(X[0, 0], X[0, 0] + 25 * np.sqrt(J * 3.5), 500); Y = np.repeat(X[None], len(xs), 0); Y[:, 0, 0] = xs
        R = rate(Y, W)[0][:, 0]; d = np.where(np.diff(R) < -1e-10)[0]
        if len(d): P.append((R[d[0]], R[d[0]:].min(), xs[d[0]]))
    a = np.median(np.array(P), 0)
    print(f"   {J:4d} cohorts: {len(P)} of {n} portfolios; medians: rate at the peak {a[0]:.2f}, lowest after it {a[1]:.2f}, the cell at the peak {a[2]:.1f} times the average")

print("B  portfolios as drawn: some cell where more claims lower the own rate (150 portfolios per row)")
for lam, cv, cap in ((5, 1, np.inf), (5, 3, np.inf), (5, 3, 10), (50, 5, np.inf), (50, 5, 10)):
    s = np.sqrt(np.log(1 + cv * cv)); out = []
    for J in (10, 30, 100):
        k = n = 0
        for _ in range(150):
            W = np.exp(rng.normal(0, .8, (J, 1))) * np.ones((1, 5)); th = np.exp(rng.normal(-.045, .3, (J, 1)))
            N = rng.poisson(lam * W * th); c = np.minimum(np.exp(rng.normal(-s * s / 2, s, N.sum())), cap)
            X = np.bincount(np.repeat(np.arange(J * 5), N.ravel()), c, J * 5).reshape(J, 5) / (lam * W)
            R0, t2 = rate(X, W)
            if t2 == 0: continue
            n += 1; i = np.arange(J * 5); Y = np.repeat(X[None], J * 5, 0); Y[i, i // 5, i % 5] += 1e-4
            k += (rate(Y, W)[0][i, i // 5] - R0[i // 5] < -1e-13).any()
        out.append(f"{J}: {k}/{n}")
    print(f"   {lam} claims a cell, size cv {cv}, cap {cap}: " + ", ".join(out))

print("C  merging equal levels by least squares: true error over stated (normal, sigma2 known)")
def best_split(x, K):                                       # largest between-group sum of squares about 0, contiguous in sorted order
    x = np.sort(x); n = len(x); S = np.r_[0, np.cumsum(x)]; f = np.r_[0, np.full(n, -np.inf)]
    for _ in range(K):
        g = np.full(n + 1, -np.inf)
        for b in range(1, n + 1): g[b] = np.max(f[:b] + (S[b] - S[:b])**2 / (b - np.arange(b)))
        f = g
    return f[n]
for n, K in ((5, 2), (20, 2), (20, 5), (50, 2), (50, 5)):
    v = np.array([best_split(rng.normal(size=n), K) / K for _ in range(1500)]); print(f"   {n} merged into {K}: {v.mean():.1f} ({v.std() / len(v)**.5:.2f})")

print("D  best plain average and z against the best linear rule: largest ratio found (20,000 random worlds per number)")
def ratio(phi, s2, v):                                      # phi, s2 (M, k); v (M, T)
    M, T = v.shape; j = np.arange(T); lag = np.abs(np.subtract.outer(j, j))
    C = (s2[:, :, None, None] * phi[:, :, None, None]**lag).sum(1); c = (s2[:, :, None] * phi[:, :, None]**(j + 1)).sum(1); s = s2.sum(1)
    K = C + np.eye(T) / v[:, None, :]; best = s - (c * np.linalg.solve(K, c[..., None])[..., 0]).sum(1); m = [s]
    for n in range(1, T + 1):
        w = np.where(j < n, v, 0); w = w / w.sum(1, keepdims=True); m.append(s - (w * c).sum(1)**2 / np.einsum('mi,mij,mj->m', w, K, w))
    return np.min(m, 0) / best
for name, k, vol in (("one drift, equal volumes", 1, 1), ("up to three drifts, equal volumes", 3, 1), ("one drift, volumes within a factor 3", 1, 3)):
    out = []
    for T in (3, 5, 10):
        phi = 1 - 10**rng.uniform(-5, -.02, (20000, k)); s2 = 10**rng.uniform(-4, 4, (20000, k)); v = vol**rng.uniform(0, 1, (20000, T))
        out.append(f"{T} years {ratio(phi, s2, v).max():.2f}")
    print("   " + name + ": " + ", ".join(out))

z = .3; w = np.array([z / 5 * sum((1 - z)**(j - i) for i in range(min(j, 4) + 1)) for j in range(300)])
print("E  overlapping years, z = 0.3: weight of the newest year, then older, %:", np.round(100 * w[:9], 1), "sum", round(w.sum(), 6))
print("F  z = N/(N + K): excess of the total, %, all levels equal / levels that vary with relative variance 1/K")
for n, K in ((20, 20), (20, 100), (100, 100)):
    N = np.arange(3000); zz = N / (N + K); lf = np.r_[0, np.cumsum(np.log(np.arange(1, 3000)))]
    p = np.exp(-n + N * np.log(n) - lf); q = n / (n + K); r = np.exp(np.r_[0, np.cumsum(np.log(K + N[:-1]))] - lf + K * np.log(1 - q) + N * np.log(q))
    print(f"   n {n}, K {K}: " + " / ".join(f"{100 * ((u * zz * N).sum() / n - (u * zz).sum()):.2f}" for u in (p, r)) + f"   (probabilities sum to {p.sum():.6f}, {r.sum():.6f})")
bad = 0
for _ in range(20000):
    k = rng.integers(2, 6); m = np.sort(rng.random(k))[::-1]; zz = rng.random(k)
    if rng.random() < .5: zz = np.sort(zz)[::-1]
    safe = (np.diff(zz) <= 0).all() and (np.diff((1 - zz) * m) <= 0).all()
    E = np.array([np.r_[np.full(i, 1e6), np.zeros(k - i)] for i in range(k + 1)] + [np.sort(rng.random(k) * 3)[::-1] for _ in range(20)])
    bad += safe != (np.diff(zz * E + (1 - zz) * m, axis=1) <= 1e-9).all()
print("G  tower rule: mismatches in 20,000 cases:", bad)
