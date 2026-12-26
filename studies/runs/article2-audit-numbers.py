"""S246: the numbers that the audit of article 2 (2026-12-26, notes/audit-articles-2-3.md) asks to print and that no saved output has.

PROTOCOL, committed before the first saved run (2026-12-26). NOT blind: an audit agent's scratch code gave values for every number below, and they are written here as "expected".
This script is new code whose purpose is to confirm them, so that the article cites a saved run. A number that comes out different is printed as it comes out here, and the audit note is corrected.
All portfolios: independent cohorts, normal data unless said otherwise; the fit is Buehlmann-Straub with tau^2 truncated at 0.
A (quadrature, no simulation; audit 2.2). Balanced, T = 5, J = 6, 10, 30, always fit / 5 % F test / 20 % F test / average. Largest error of a rule relative to the better of always fitting and the average,
  over z = 0.0001, 0.001, 0.01, 0.02, ..., 0.95, and where. Expected: always fit 69, 79, 96 % near z = 0; 5 % test 30, 34, 41 % (its largest over z). Also how much better the 5 % test is than always fitting near z = 0
  (expected 23, 25, 28 %).
B (quadrature; 2.11). T = 2, J = 6: largest extra error of the 20 % and the 5 % test over always fitting (expected 14 and 67 %). T = 5 is printed as a check against S206 (27.2 and 5.5 % for J = 6 there).
C (simulation, 400 000 draws; 2.15). J = 30 equal cohorts, z = 0.2, noise variance KNOWN, normal levels; noise of a cohort mean: normal; +-10 standard deviations with total probability 1/100 and 0 otherwise;
  one-sided two-point (10 with probability 1/101, else -0.1). Price summed over cohorts (error of the fit minus error with the true tau^2) over the normal price. Expected about 17 for both.
  Counts against "a normal price is not always a safe figure": a ratio below 1.5. Same laws with sigma^2 estimated from T = 5 periods whose cell noise has that law: ratio, no expectation above 1.
D (simulation; 2.19). Ten and forty independent cohorts, volumes over a factor 30 on a log scale, T = 5, median volume with z = 0.2 (S222's world): per cohort price over gain against the average, 2 000 000 and 400 000 draws.
  Expected: of ten, the five smallest above 1; of forty, none. A cohort within 3 standard errors of 1 is reported as undecided.
Seed 246. Run: python3 studies/runs/article2-audit-numbers.py   (about two minutes)
"""
import numpy as np
from scipy import stats
rng = np.random.default_rng(246)

def bal(J, T, zs, N=400000):
    """Errors (units of the variance of a cohort mean, s) of always fit, 20 % test, 5 % test, average. F ratio by quantiles of a beta law."""
    n = J * (T - 1); a, b = (J - 1) / 2, n / 2
    B = stats.beta.ppf((np.arange(N) + .5) / N, a, b); f = (B / (J - 1)) / ((1 - B) / n)
    c = [0, stats.f.ppf(.8, J - 1, n), stats.f.ppf(.95, J - 1, n)]; S = B * 2 * (a + b) / (J - 1); out = []
    for z in zs:
        F = f / (1 - z); q = np.maximum(1 - 1 / F, 0)
        base = (1 - z) * (z + (1 - z) / J)
        out.append([base + (J - 1) / J * np.mean((np.where(F > k, q, 0) - z) ** 2 * S) for k in c] + [base + (J - 1) / J * z * z])
    return np.array(out)

zs = np.r_[1e-4, .001, np.arange(.01, .955, .01)]
print("A. T = 5: largest error over that of the better of 'always fit' and 'average', at z; last column: 5 % test against always fit at z = 0.0001")
for J in (6, 10, 30):
    e = bal(J, 5, zs); best = np.minimum(e[:, 0], e[:, 3]); r = 100 * (e / best[:, None] - 1); k = r.argmax(0)
    print(f"  J = {J:2d}: " + " | ".join(f"{n} +{r[k[i], i]:.1f} % at {zs[k[i]]:.4g}" for i, n in enumerate(("always fit", "test 20 %", "test 5 %", "average")))
          + f" | {100 * (e[0, 2] / e[0, 0] - 1):.1f} %")
print("B. largest extra error over always fit, at z")
for J, T in ((6, 2), (6, 5)):
    e = bal(J, T, zs); r = 100 * (e / e[:, :1] - 1); k = r.argmax(0)
    print(f"  J = {J}, T = {T}: test 20 % +{r[k[1], 1]:.1f} % at {zs[k[1]]:.2f}, test 5 % +{r[k[2], 2]:.1f} % at {zs[k[2]]:.2f}")

def noise(law, shape):
    if law == 'normal': return rng.standard_normal(shape)
    u = rng.random(shape)
    return np.where(u < .005, 10., np.where(u < .01, -10., 0.)) if law == 'two-sided' else np.where(u < 1 / 101, 10., -.1)

def ratio_table(est):
    J, z, T = 30, .2, 5; t2 = z / (1 - z); ref = None
    for law in ('normal', 'two-sided', 'one-sided'):
        d = []
        for _ in range(100):
            th = t2 ** .5 * rng.standard_normal((4000, J))
            if est:
                x = th[:, :, None] + T ** .5 * noise(law, (4000, J, T)); m = x.mean(2); s2 = x.var(2, ddof=1).mean(1) / T
            else: m = th + noise(law, (4000, J)); s2 = np.ones(4000)
            S = m.var(1, ddof=1); zh = np.maximum(S - s2, 0) / S; g = m.mean(1, keepdims=True); c = m - g
            d.append((((g + zh[:, None] * c - th) ** 2 - (g + z * c - th) ** 2).sum(1)).mean())
        d = np.array(d); p, se = d.mean(), d.std(ddof=1) / 10; ref = ref or p
        print(f"  sigma^2 {'estimated' if est else 'known    '} | {law:9s} | price {p:.3f} (s.e. {se:.3f}) | over normal {p / ref:.2f} (s.e. {se / ref:.2f})")
print("C. 30 equal cohorts, z = 0.2, price summed over cohorts, in units of the noise variance of a mean"); ratio_table(False); ratio_table(True)

print("D. price over gain per cohort, smallest to largest (standard error)")
for J, blocks in ((10, 100), (40, 20)):
    w = 30 ** (np.arange(J) / (J - 1)); W = 5 * w; s2 = np.median(W) * 4; A = []
    def rule(m, k):
        z = W / (W + k); s = z.sum(1, keepdims=True); mu = (z * m).sum(1, keepdims=True) / s
        return z * m + (1 - z) * mu
    for _ in range(blocks):
        n = 20000; u = rng.standard_normal((n, J)); m = u + rng.standard_normal((n, J)) * np.sqrt(s2 / W); r = s2 * rng.chisquare(4 * J, n) / (4 * J)
        mu = (W * m).sum(1, keepdims=True) / W.sum()
        t = np.maximum(((W * (m - mu) ** 2).sum(1) - (J - 1) * r) / (W.sum() - (W ** 2).sum() / W.sum()), 0)[:, None]
        k = r[:, None] / np.where(t > 0, t, 1)
        fit = np.where(t > 0, rule(m, k), mu)
        A.append([((q - u) ** 2).mean(0) for q in (fit, rule(m, np.full((n, 1), s2)), np.broadcast_to(mu, m.shape))])
    A = np.array(A); M = A.mean(0); R = (M[0] - M[1]) / (M[2] - M[1]); d = A[:, 0] - A[:, 2]; t = d.mean(0) / (d.std(0, ddof=1) / blocks ** .5)
    se = np.abs(((A[:, 0] - A[:, 1]) - R * (A[:, 2] - A[:, 1])).std(0, ddof=1) / blocks ** .5 / (M[2] - M[1]))
    print(f"  J = {J}: " + ", ".join(f"{a:.3f} ({b:.3f})" for a, b in zip(R, se)))
    print(f"    lose for certain (t > 3): {int((t > 3).sum())}; gain (t < -3): {int((t < -3).sum())}; undecided: {int((np.abs(t) <= 3).sum())}; summed {(M[0] - M[1]).sum() / (M[2] - M[1]).sum():.3f}")
