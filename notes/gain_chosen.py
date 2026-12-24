"""Illustration for Findings 178 and 179 (exploration, not evidence): how many cohorts the lower limit for the
mean gain of the whole procedure needs (`procedure_shown_equal`, `procedure_shown_five`).

Five equal years a cohort, cohort noise variance 1 in own-noise units, normal levels, `credibility` the weight on
own experience of the right k at the median volume; equal volumes or log-uniform volumes 1 to 5. Error 5 % in all: beta = 2.5 %
(vL from `lower_limit`, eta = 0.2) and D/T^2 = 2.5 %. Scan of 99 values of p. 200 portfolios a cell.
Prints the share of portfolios with a yes and the mean gain shown (0 if no) over the gain of the best fixed k at
these levels. Usage: python3 notes/gain_chosen.py [seed]
"""
import math
import sys
from concurrent.futures import ProcessPoolExecutor
import numpy as np

T, N, ETA, BETA = 5, 200, 0.2, 0.025
LAWS = ["normal", "gamma", "lognormal", "rare"]


def noise(rng, law, shape):
    """One year's claims noise, mean 0, variance 1."""
    if law == "normal":
        return rng.standard_normal(shape)
    if law == "gamma":  # skewness 2
        return rng.exponential(size=shape) - 1
    if law == "lognormal":  # sigma = 1
        z = np.exp(rng.standard_normal(shape))
        return (z - math.exp(0.5)) / math.sqrt((math.e - 1) * math.e)
    p = 0.02  # a claim in one year of fifty
    return ((rng.random(shape) < p) - p) / math.sqrt(p * (1 - p))


def lower(s):
    f = lambda x: np.log1p(ETA * (s / x - 1)).sum() - math.log(1 / BETA)
    lo, hi = 1e-9, 10.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) >= 0 else (lo, mid)
    return lo


def cell(a):
    seed, law, spread, z, J = a
    rng = np.random.default_rng([seed, LAWS.index(law), spread, int(10 * z), J])
    kap = 2 * T / (T - 1)
    R = spread
    if R == 1:
        C, D = (4 + math.sqrt(kap)) * math.sqrt(J) + 2, 1.0
    else:
        sc = (2 - 1 / R) * math.log(4 * R - 1)
        C, D = (2 * (1 + math.sqrt(2)) * math.sqrt(sc) + 4 * math.sqrt(kap)) * math.sqrt(J) + 6, 2.5
    TT = math.sqrt(D / 0.025)
    p = np.linspace(0.01, 0.99, 99)[:, None]
    yes, ratio = 0, 0.0
    for _ in range(N):
        w = np.ones(J) if R == 1 else np.exp(rng.uniform(0, math.log(R), J))
        w[0] = 1.0
        kr = math.sqrt(R) * (1 - z) / z  # the right k at the median volume
        mu = rng.standard_normal(J) / math.sqrt(kr)
        e = noise(rng, law, (J, T)) * math.sqrt(T)  # own mean has variance 1 (times 1/w)
        m = e.mean(1)
        s = e.var(1, ddof=1) / T
        h = w / w.sum()
        x = np.sqrt(w) * (mu + m / np.sqrt(w) - (h * (mu + m / np.sqrt(w))).sum())
        al = np.sqrt(w) * (mu - (h * mu).sum())
        c = (1 - p) / (1 - p + p * w)
        S = ((2 * c - c * c) * (1 - h)).sum(1)
        v = lower(s)
        g1 = ((1 - p) / (1 - p + p))[:, 0]
        L = v * (S - C) - (np.sqrt((c * c * x * x).sum(1)) + TT * g1 * math.sqrt(v)) ** 2
        best = (S - (c * c * al * al).sum(1)).max()
        l = max(0.0, L.max())
        yes += l > 0
        ratio += l / best / N
    return a, yes / N, ratio


if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261224
    grid = [(seed, l, R, z, J) for R in (1, 5) for z in (0.5, 0.7) for l in LAWS for J in (300, 1000, 3000, 10000)]
    print(f"seed {seed}; share of yes / gain shown over best fixed k's gain, J = 300, 1000, 3000, 10000")
    with ProcessPoolExecutor() as ex:
        res = {a: (y, r) for a, y, r in ex.map(cell, grid)}
    for R in (1, 5):
        for z in (0.5, 0.7):
            for l in LAWS:
                print(f"volumes 1 to {R}, credibility {z}, {l:9s}", "  ".join("%4.0f%% %.2f" % (100 * res[(seed, l, R, z, J)][0], res[(seed, l, R, z, J)][1]) for J in (300, 1000, 3000, 10000)))
