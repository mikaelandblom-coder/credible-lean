"""Finding 189: the guard for the volume-weighted mean; how even can three blocks of years be, and how close is the bound?

Rule (Lean: `cutsGuard` with one cut, `weighted_unknown`): volume-weighted mean of the years less eta times the step from three blocks of years (block means weighted by volume within the block).
Part 1: the proved price 1 - eta (1/3 - eps - eta/4) / (1 + eps)^2 at the best eta <= (1 - eps)^2 / 2, and the proved largest error, for each imbalance eps = largest |3 share - 1|.
Part 2: the best cut of T years into three blocks (all cuts tried), year volumes lognormal with the given sd around a common size, 4000 cohorts (500 for nine and ten years): median and 90 % quantile of eps, share of cohorts with a guarantee of at least 3 %.
Part 3: the largest price and error found over three independent two-point laws with free variances, shares 1/3 (1 + eps), 1/3, 1/3 (1 - eps) (Nelder-Mead from random starts; a search, no proof).
Run: python3 notes/weighted_guard.py  (about 10 seconds)
"""
import itertools
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(189)

def bound(eps):
    eta = min(max(0, 2 * (1 / 3 - eps)), (1 - eps) ** 2 / 2)
    return eta, 1 - eta * (1 / 3 - eps - eta / 4) / (1 + eps) ** 2, 1 + eta * (1 + eps + eta / 4) / (1 - eps) ** 2

print('1. eps   eta   price   largest error (both proved, own experience = 1)')
for eps in (0, .02, .05, .1, .15, .2, .25, .3):
    print(f'   {eps:<5} {bound(eps)[0]:.2f}  {bound(eps)[1]:.3f}   {bound(eps)[2]:.3f}')

print('2. years  sd of log volume   eps median  90 %   share of cohorts with price <= 0.97')
for T in range(3, 11):
    cuts = np.array([c for c in itertools.product(range(3), repeat=T - 1) if len(set(c) | {0}) == 3])
    cuts = np.hstack([np.zeros((len(cuts), 1), int), cuts])
    M = np.stack([(cuts == k) for k in range(3)]).astype(float)            # block, cut, year
    for sd in (.1, .3):
        w = np.exp(sd * rng.normal(size=(4000 if T < 9 else 500, T))); h = w / w.sum(1, keepdims=True)
        e = np.concatenate([np.abs(3 * np.einsum('kct,jt->jkc', M, h[i:i + 100]) - 1).max(1).min(1) for i in range(0, len(h), 100)])
        print(f'   {T:<6} {sd:<16}   {np.median(e):.3f}      {np.quantile(e, .9):.3f}  {100 * np.mean([bound(x)[1] <= .97 for x in e]):4.0f} %')

I = np.array(list(itertools.product(range(2), repeat=3)))
def error(th, m, h, eta):
    P, x, v = np.ones(8), np.zeros((8, 3)), 0
    for t in range(3):
        p, s = 1 / (1 + np.exp(np.clip(th[2 * t], -9, 9))), np.exp(np.clip(th[2 * t + 1], -4, 4))
        a = np.array([np.sqrt((1 - p) / p), -np.sqrt(p / (1 - p))]) * s; P = P * np.array([p, 1 - p])[I[:, t]]; x[:, t] = a[I[:, t]]; v += h[t] ** 2 * s * s
    mu = m * np.sqrt(v); y = mu + x.mean(1); S = ((x - x.mean(1)[:, None]) ** 2).sum(1) / 6; q = S + y * y
    g = np.where(q > 0, y * S / np.where(q > 0, q, 1), 0)
    return (P * (x @ h - eta * g) ** 2).sum() / v

print('3. eps   eta   largest price found (proved)   largest error found (proved)')
for eps in (0, .05, .1, .2):
    h = np.array([1 + eps, 1, 1 - eps]) / 3; eta, C, E = bound(eps)
    def worst(m, n=8):
        return max(-minimize(lambda t: -error(t, m, h, eta), rng.normal(0, 1.5, 6), method='Nelder-Mead', options=dict(maxiter=500)).fun for _ in range(n))
    pr = max(worst(m) - m * m / (1 + m * m) for m in (0, .3, .7, 1.2, 2)); er = max(worst(m) for m in (-30, 30, 3))
    print(f'   {eps:<5} {eta:.2f}  {pr:.3f} ({C:.3f})   {er:.3f} ({E:.3f})')
