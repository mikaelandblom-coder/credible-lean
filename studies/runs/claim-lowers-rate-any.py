#!/usr/bin/env python3
"""S265, POST HOC (thought of after claim-lowers-rate.py had run): the same with ANY single claim taken away, not only the group's largest.
Why: a reviewer's scratch runs found a rise in 2 to 7 % of portfolios, the protocol run in at most 0.9 %. A claim in a good year of a cheap group makes the
data look less noisy, so it can lower that group's rate too; the largest claim seldom sits there. Same worlds and scores, but only 1 and 5 claims a cell,
10 and 30 groups, 3 and 5 years; 500 portfolios each, new stream. The protocol's border (5 % of portfolios with a rise of 5 %) is only shown for comparison.
Run: python3 studies/runs/claim-lowers-rate-any.py
"""
import importlib.util, os
import numpy as np
from multiprocessing import Pool
sp = importlib.util.spec_from_file_location("clr", os.path.join(os.path.dirname(os.path.abspath(__file__)), "claim-lowers-rate.py")); M = importlib.util.module_from_spec(sp); sp.loader.exec_module(M)

def world(a):
    i, lam, J, T, cap = a; rng = np.random.default_rng([265, 1000 + i]); out = []; s = np.sqrt(np.log(10.))
    for _ in range(500):
        W = np.exp(rng.normal(0, .8, (J, 1))) * np.ones((1, T)); th = np.exp(rng.normal(-.045, .3, (J, 1)))
        n = rng.poisson(lam * W * th); cell = np.repeat(np.arange(J * T), n.ravel()); c = np.minimum(np.exp(rng.normal(-s * s / 2, s, len(cell))), cap)
        X = np.bincount(cell, c, J * T).reshape(J, T) / (lam * W); R0 = M.rates(X, W); best = -1; good = False
        for b in range(0, len(c), 200):
            q = np.arange(b, min(b + 200, len(c))); r = np.arange(len(q)); j, t = cell[q] // T, cell[q] % T
            Y = np.repeat(X[None], len(q), 0); Y[r, j, t] -= c[q] / (lam * W[j, 0]); e = M.rates(Y, W)[r, j] / R0[j] - 1; x = e.argmax()
            if e[x] > best: best = e[x]; m = (X[j[x]] * W[j[x]]).sum() / W[j[x]].sum(); good = X[j[x], t[x]] < m
        out.append((best, good))
    p = np.array([o[0] for o in out]); g = np.array([o[1] for o in out])
    return a, [100 * (p > 1e-9).mean(), 100 * (p >= .01).mean(), 100 * (p >= .05).mean(), 100 * p.max(), 100 * g[p > 1e-9].mean() if (p > 1e-9).any() else np.nan]

if __name__ == "__main__":
    jobs = [(i, *a) for i, a in enumerate((l, J, T, cap) for cap in (10., np.inf) for l in (1, 5) for J in (10, 30) for T in (3, 5))]
    with Pool(4) as p: res = p.map(world, jobs, chunksize=1)
    print("Share of 500 portfolios (%) in which some group's rate is higher without one of its claims (any claim)")
    print(" cap  claims groups years |   any   >=1%   >=5%  largest rise %  | of those with a rise: claim in a year below the group's own mean, %")
    for (i, l, J, T, cap), r in res: print(f"{cap:4.0f} {l:7d} {J:6d} {T:5d} | {r[0]:5.1f} {r[1]:6.1f} {r[2]:6.1f} {r[3]:10.1f}       | {r[4]:6.0f}")
