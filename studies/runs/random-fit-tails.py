"""EXPLORATION, no protocol: numbers behind Finding 197 (how skewed may claims be for Buehlmann-Straub with its own random tau-hat^2?).
Written after the results were seen; it repeats the checks, it does not test anything on fresh ground. No simulation: linear programmes and sums.
Two cohorts, sigma^2 = 1 known, own noise variance 1, tau-hat^2 cut at zero; b = the other cohort's noise variance, best = 1 - 1/(1 + b + 2 tau^2).
  A  the theorem's assumption (own noise has mean zero given everything else), nothing more: the largest error over own experience's, by linear
     programme over the noise law for each fixed remainder u; r = w2/(w1 + w2). Grid laws, so a lower limit of the true worst case.
  B  the example worked by hand: own noise +-1, remainder +-2, independent, r near 1
  C  the counterexample in Lean (FittedHeavyTails), by enumeration
  D  the classical model (levels with one law, all four variables independent): laws found by alternating linear programmes that maximise the error,
     under a shape condition on both noises. A search: each number is a LOWER limit of the worst case, so "below 1" is no proof of safety.
Run: python3 studies/runs/random-fit-tails.py   (needs numpy, scipy; about a minute on four cores)
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
from itertools import product
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog

pull = lambda t: t / np.maximum(t * t, 1)


def worst_given(r):
    e = np.unique(np.concatenate([np.linspace(-6, 6, 601), -np.geomspace(6, 300, 40), np.geomspace(6, 300, 40)]))
    best = (0,)
    for u in np.linspace(0, 4, 81):
        gain = -2 * e * pull(u + e) + r * pull(u + e) ** 2          # error in units of own experience, less 1; E e^2 = r
        R = linprog(-gain, A_eq=[np.ones_like(e), e], b_eq=[1, 0], A_ub=[e * e], b_ub=[r], method='highs')
        best = max(best, (1 - R.fun, u))
    return r, *best


def enum(own, other, levels, b):
    """Error of the fit for cohort 1; each law a list of (value, probability)."""
    return sum(p * q * s * t * (x - (d := l + x - k - y) / max(d * d, 1 + b)) ** 2
               for (x, p), (y, q), (l, s), (k, t) in product(own, other, levels, levels))


G = np.linspace(-6, 6, 49)


def search(job):
    """Alternating linear programmes; kap = cap on the kurtosis of both noises (None: no cap); sym = all laws symmetric."""
    b, t2, sym, kap, seed = job
    n, V, rng = len(G), 1 + b, np.random.default_rng(seed)
    x, y, l = G, G * np.sqrt(b), G * np.sqrt(t2)
    D = x[:, None, None, None] - y[None, :, None, None] + l[None, None, :, None] - l[None, None, None, :]
    F = (x[:, None, None, None] - D / np.maximum(D * D, V)) ** 2

    def lp(c, z, var, cap):
        if sym:
            c = (c + c[::-1]) / 2
        R = linprog(-c, A_eq=[np.ones(n), z, z * z], b_eq=[1, 0, var], method='highs',
                    A_ub=None if cap is None else [z ** 4], b_ub=None if cap is None else [cap * var ** 2])
        return (R.x + R.x[::-1]) / 2 if sym else R.x

    top = 0
    for _ in range(2):
        p, q, m = (lp(rng.normal(size=n), *a) for a in ((x, 1, kap), (y, b, kap), (l, t2, None)))
        old = 0
        for _ in range(12):
            Fm = np.einsum('abcd,c,d->ab', F, m, m, optimize=True)
            p = lp(Fm @ q, x, 1, kap)
            q = lp(p @ Fm, y, b, kap)
            Q = np.einsum('abcd,a,b->cd', F, p, q, optimize=True)
            Q = (Q + Q.T) / 2
            new = lp(Q @ m, l, t2, None)
            val, a = max(((h := (1 - a) * m + a * new) @ Q @ h, a) for a in np.linspace(0, 1, 21))
            m = (1 - a) * m + a * new
            if val - old < 1e-6:
                break
            old = val
        top = max(top, val)
    best = 1 - 1 / (1 + b + 2 * t2)
    return top / max(1, 2 * best), top, best, b, t2


if __name__ == '__main__':
    with Pool(4) as pool:
        print('A  worst error over own experience (lower limit) | proved bound min(1 + 3r, 2.2 + 0.3r) | any law, 2(1 + r)')
        for r, k, u in pool.map(worst_given, (.05, .1, .2, .3, .5, .7, .9, 1)):
            print(f'   r = {r:<4}: {k:.3f} (u = {u:.2f}) | {min(1 + 3 * r, 2.2 + .3 * r):.3f} | {2 + 2 * r:.3f}')
        print('B  noise +-1, remainder +-2: {:.4f}'.format(np.mean([(x - pull(x + u)) ** 2 for x in (-1, 1) for u in (-2, 2)])))
        coin = lambda h: [(h, .5), (-h, .5)]
        for x in (3, 5, 10, 30):
            p = 1 / (2 * x * x)
            err = enum([(0, 1 - 2 * p), (x, p), (-x, p)], coin(.1), coin(.5), .01)
            print(f'C  own noise 0 or +-{x} (kurtosis {x * x}), other +-0.1, levels +-0.5: error {err:.4f}, 2 best {2 - 2 / 1.51:.4f}')
        print('D  largest error / max(own, 2 best) found, levels with one law, all independent; values on a grid up to 6 standard deviations')
        worlds = list(product((.01, .1, .5, 1), (.2, .35, .5, .8)))
        for sym in (True, False):
            for kap in (3, 5, 6, 7, 8, 12, 20, None):
                w = max(pool.map(search, [(b, t, sym, kap, 197) for b, t in worlds]))
                print('   {:<13} kurtosis <= {:<4}: {:.3f} (error {:.3f}, best {:.3f}, v2/v1 {}, tau^2/v1 {})'.format(
                    'symmetric' if sym else 'any skewness', str(kap), *w), flush=True)
