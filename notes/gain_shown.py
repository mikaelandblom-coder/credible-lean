"""Finding 173/174: how much of credibility's gain over own experience the bounds show (a numerical illustration of proved bounds, not evidence for them).

EXPLORATION, all settings below were fixed before this version was run; earlier looks by a counterexample hunter used a k tuned to the data and a mixture of bets.
World: J cohorts, n years, volumes w (equal, or 1..5 in turn), levels normal around one mean with own-noise spread so that the average credibility of the best
k is about z; the average fitted by volume on the same data. k fixed in advance: the right k = v/tau2 (tau2 the levels' variance), or a quarter of it.
Laws of a year's claims noise (mean 0, variance v/volume): normal; gamma with skewness 2; lognormal sigma = 1; a rare claim of probability 2 %.
Bounds: (F) gain_shown with t from alpha = 2.5 % and lower_limit with one bet eta = 0.2, beta = 2.5 %; (K) gain_shown_kurt at 5 % with the TRUE kurtosis
of the own means and the TRUE standard error of s (an actuary would not know them). Reported, over R = 400 portfolios: share of portfolios where the bound is
positive, mean of the positive part over the true mean gain (levels at hand), share of wrong positives (bound > true gain).
"""
import numpy as np

R, n, eta, beta = 400, 5, 0.2, 0.025
rng = np.random.default_rng(20261224)


def noise(law, shape):
    if law == "normal":
        return rng.normal(size=shape), 0.0
    if law == "gamma":
        return rng.gamma(1.0, 1.0, size=shape) - 1, 6.0
    if law == "lognormal":
        s2 = 1.0
        x = np.exp(rng.normal(size=shape)) - np.exp(s2 / 2)
        return x / np.sqrt((np.exp(s2) - 1) * np.exp(s2)), np.exp(4 * s2) + 2 * np.exp(3 * s2) + 3 * np.exp(2 * s2) - 6
    q = 0.02
    return ((rng.random(shape) < q) - q) / np.sqrt(q * (1 - q)), (1 - 6 * q * (1 - q)) / (q * (1 - q))


def low(sj):
    """largest vL with prod(1 + eta (s_j/vL - 1)) >= 1/beta, row by row"""
    lo, hi = np.zeros(len(sj)), sj.mean(1) * (1 + 1e-9)
    for _ in range(45):
        mid = (lo + hi) / 2
        ok = np.log1p(eta * (sj / np.maximum(mid, 1e-300)[:, None] - 1)).sum(1) >= np.log(1 / beta)
        lo, hi = np.where(ok, mid, lo), np.where(ok, hi, mid)
    return lo


def run(law, J, z, div, uneq):
    w = 1.0 + np.arange(J) % 5 if uneq else np.ones(J)
    W = w.sum()
    tau2 = z / (1 - z) / w.mean()  # v = 1
    k = 1 / tau2 / div
    c = k / (w + k)
    mu = rng.normal(size=(R, J)) * np.sqrt(tau2)
    x, exk = noise(law, (R, J, n))
    e = x.mean(2) / np.sqrt(w / n)  # year noise variance n/w (n equal years), own mean variance 1/w
    sj = x.var(2, ddof=1)
    y = mu + e
    a2 = w * (mu - (mu @ w)[:, None] / W) ** 2
    x2 = w * (y - (y @ w)[:, None] / W) ** 2
    S = ((2 * c - c**2) * (1 - w / W)).sum()
    C = (c * (1 - w / W)).sum()
    g = S - (c**2 * a2).sum(1)
    cm = c.max()
    t = np.sqrt(1 / 0.025 - 1)
    vL = low(sj)
    X = (c**2 * x2).sum(1)
    LF = vL * S - (np.sqrt(X) + t * cm * np.sqrt(vL)) ** 2
    q = np.sqrt(1 / 0.05 - 1)
    K = 2 + max(exk, 0) / n
    r = np.sqrt((2 / (n - 1) + exk / n) / J)
    m = q * (np.sqrt(K * (c**4).sum()) + 2 * cm * np.sqrt(S) + 2 * C * r)
    LK = (2 * C - m) * sj.mean(1) - X
    f = lambda L: "%4.0f%% %5.2f %5.2f%%" % (100 * (L > 0).mean(), np.maximum(L, 0).mean() / g.mean(), 100 * ((L > 0) & (L > g)).mean())
    print(f"{law:9s} J={J:<5d} z={z} {'k' if div == 1 else 'k/4':4s}{'1..5 ' if uneq else 'equal'} true gain {100 * g.mean() / J:5.1f}% of own error | F {f(LF)} | K {f(LK)}")


print("columns: share positive, shown/true, share wrong; F = any claims law, K = with the true kurtosis")
for law in ("normal", "gamma", "lognormal", "rare"):
    for uneq in (False, True):
        for div in (1, 4):
            for z in (0.5, 0.7):
                for J in (30, 100, 300, 1000):
                    run(law, J, z, div, uneq)
