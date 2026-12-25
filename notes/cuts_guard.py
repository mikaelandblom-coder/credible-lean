"""Finding 190: the guard without a known variance for any volumes: the guarantee computed from the volumes alone, and a search for a case above it.

Rule `cutsGuard` (Lean): volume-weighted mean of the years less sum_q a_q step_q, step_q from cut q of some or all years into three blocks. `cuts_price` (Lean): with H the volume share of a year's block, s the cut's share of the volume,
eps = largest |3 H / s - 1| in the cut, for every year t: 2 sum a s + 4 sum_{q with t} a s / (9 H^2) <= 3 and p <= sum_{q with t} (a s (1/3 - eps) - a sum(a) / 4) / (9 H^2) give price <= 1 - p (own experience = 1).
For a given sum of the weights this is a linear programme in a; the sum is tried on a grid. All cuts with eps < 1/3 are candidates.
Part 1: year volumes lognormal around one size (seed 190), 200 cohorts a cell (40 at six years, 20 at seven): median and 90 % quantile of the guaranteed price, share of cohorts at 0.97 or below.
Part 2: the volumes of real cohorts (volumes only, no claims read): 200 cohorts drawn from each table, 40 where seven years.
Part 3: largest price and error found for five years with volumes 3 2 4 3 5 (two-point laws, one for each year, free variances; Nelder-Mead; a search, no proof) against the guarantee.
Run: python3 notes/cuts_guard.py  (about a minute; needs scipy)
"""
import csv
import itertools
import pathlib
import numpy as np
from scipy.optimize import linprog, minimize

rng = np.random.default_rng(190)
DATA = pathlib.Path(__file__).resolve().parent.parent / 'studies/data'

def cuts(T):
    out = []
    for c in itertools.product(range(4), repeat=T):   # 3 = year left out; blocks numbered in order of appearance
        if list(dict.fromkeys(x for x in c if x < 3)) == [0, 1, 2]: out.append(c)
    return np.array(out)
C = {T: cuts(T) for T in range(3, 8)}

def best(w, grid=(.05, .1, .2, .3, .4, .5, .65)):
    """(guaranteed price, cuts, weights)"""
    h = np.asarray(w, float) / np.sum(w); T = len(h); c = C[T]
    H = np.stack([(c == k) @ h for k in range(3)], 1); s = H.sum(1); eps = np.abs(3 * H / s[:, None] - 1).max(1); ok = eps < 1 / 3
    c, H, s, eps = c[ok], H[ok], s[ok], eps[ok]; b = (1, None, None)
    if not len(c): return b
    r = np.where(c < 3, 1 / (9 * np.take_along_axis(np.c_[H, np.ones(len(c))], c, 1) ** 2), 0)
    for al in grid:
        A = np.vstack([np.c_[-((s * (1 / 3 - eps) - al / 4)[:, None] * r).T, np.ones(T)], np.c_[(2 * s[:, None] + 4 * s[:, None] * r).T, np.zeros(T)]])
        x = linprog(np.r_[np.zeros(len(c)), -1], A_ub=A, b_ub=np.r_[np.zeros(T), 3 * np.ones(T)], A_eq=[np.r_[np.ones(len(c)), 0]], b_eq=[al], bounds=[(0, None)] * len(c) + [(None, None)])
        if x.status == 0 and 1 + x.fun < b[0]: keep = x.x[:-1] > 1e-9; b = (1 + x.fun, c[keep], x.x[:-1][keep])
    return b

def row(name, W):
    v = np.array([best(w)[0] for w in W]); print(f'   {name:<34}{len(v):5}   {np.median(v):.3f}    {np.quantile(v, .9):.3f}   {100 * np.mean(v <= .97):4.0f} %', flush=True)

print('1. years, sd of log volume         cohorts  median   90 %    price <= 0.97')
for T in range(3, 8):
    print(f'   {T} equal: {best(np.ones(T))[0]:.3f}')
    for sd in (.1, .3, .6): row(f'{T}, {sd}', np.exp(sd * rng.normal(size=({6: 40, 7: 20}.get(T, 200), T))))

print('2. volumes of real cohorts')
def real(file, unit, per, vol, last, n, keep=lambda r: True):
    d = {}
    for r in csv.DictReader(l for l in open(DATA / file) if not l.startswith('#')):
        if keep(r): d.setdefault(r[unit], {})[r[per]] = float(r[vol] or 0)
    ys = sorted({y for v in d.values() for y in v})[-last:]
    W = np.array([[v.get(y, 0) for y in ys] for v in d.values()]); W = W[(W > 0).all(1)]
    row(f'{file.split("/")[-1][:-4]}, {last} years', W[rng.permutation(len(W))[:n]])
real('workerscomp.csv', 'CL', 'YR', 'PR', 7, 40); real('workerscomp.csv', 'CL', 'YR', 'PR', 5, 200)
for f in ('comauto', 'othliab', 'wkcomp'): real(f'cas-{f}.csv', 'GRCODE', 'AY', 'PREM', 5, 200)
real('eumtpl-cells.csv', 'cohort', 'year', 'W', 3, 200, lambda r: r['def'] == 'prov_gender_fuel' and r['type'] == 'all')

print('3. five years, volumes 3 2 4 3 5')
w = np.array([3, 2, 4, 3, 5.]); h = w / w.sum(); C0, c, a = best(w); I = np.array(list(itertools.product(range(2), repeat=5)))
def error(th, m):
    P, x, v = np.ones(32), np.zeros((32, 5)), 0
    for t in range(5):
        p, sd = 1 / (1 + np.exp(np.clip(th[2 * t], -9, 9))), np.exp(np.clip(th[2 * t + 1], -4, 4)); z = np.array([np.sqrt((1 - p) / p), -np.sqrt(p / (1 - p))]) * sd
        P = P * np.array([p, 1 - p])[I[:, t]]; x[:, t] = z[I[:, t]]; v += h[t] ** 2 * sd * sd
    mu = m * np.sqrt(v); r = mu + x @ h
    for cq, aq in zip(c, a):
        b = np.stack([x[:, cq == k] @ h[cq == k] / h[cq == k].sum() for k in range(3)], 1); y = mu + b.mean(1); S = ((b - b.mean(1)[:, None]) ** 2).sum(1) / 6; q = S + y * y
        r = r - aq * np.where(q > 0, y * S / np.where(q > 0, q, 1), 0)
    return (P * (r - mu) ** 2).sum() / v
def worst(m): return max(-minimize(lambda t: -error(t, m), rng.normal(0, 1.5, 10), method='Nelder-Mead', options=dict(maxiter=500)).fun for _ in range(5))
print(f'   {len(c)} cuts, sum of weights {a.sum():.2f}; guaranteed {C0:.3f}, largest price found {max(worst(m) - m * m / (1 + m * m) for m in (0, .3, .7, 1.2, 2)):.3f}, largest error found {max(worst(m) for m in (3, -30, 30)):.3f}')
