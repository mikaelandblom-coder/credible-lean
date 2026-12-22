"""Checks of Peixoto & Harville (1986, JASA 81) and Peixoto (1988, JSPI 19) against article 2 (literature.md 10cn).

Balanced one-way normal model, J cohorts, T periods; theta = 1 - z (their rho, theta); units s = var of a cohort mean
(level + unshared noise) = 1. Their estimators: theta^ = m * D/S2, truncated at 1 or not; m = 1 is the ANOVA fit
(article 2's z^), m = (J-3)n/((J-1)(n+2)) James-Stein, m = J/(J-1) maximum likelihood (independent cohorts).
n = J(T-1) independent cohorts (1986); n = (J-1)(T-1) with fixed period effects (1988, Model 4.2, one cell each).
  1  Untruncated: (3.10)/(2.10) equals article 2, Theorem 6.9, in cases (I) and (C).
  2  Truncated: closed form (3.12)/(2.12) (incomplete beta) equals the integral over the two chi-square laws.
  3  Against the cohort's own mean (their "least squares predictor"): when the fit wins for every z.
  4  Which multiplier m? Excess error of the truncated fits, and the z above which they beat the portfolio average.
Run: python3 studies/runs/peixoto-harville-check.py   (numpy; output peixoto-harville-check.out.txt; seconds)
"""
import math
import numpy as np


def chi2_grid(k, m=1500):
    lo, hi = -40 / min(k, 40) - 9 / math.sqrt(k), math.log(1 + 14 / math.sqrt(k) + 40 / k)
    u = np.linspace(lo, hi, m)
    p = np.exp(0.5 * k * (math.log(k / 2) + u) - 0.5 * k * np.exp(u) - math.lgamma(k / 2)) * (u[1] - u[0])
    return np.exp(u), p


def quad(J, n, z, m=1.0, trunc=True):
    """E (z^ - z)^2 S2"""
    a, pa = chi2_grid(J - 1)
    d, pd = chi2_grid(n)
    th = m * (1 - z) * d[None, :] / a[:, None]
    if trunc:
        th = np.minimum(th, 1)
    return float((pa * a) @ ((th - (1 - z)) ** 2 @ pd))


def ibeta(x, a, b, m=200001):
    """regularized incomplete beta, Simpson after t = sin^2(phi)"""
    f = np.linspace(0, math.asin(math.sqrt(x)), m)
    with np.errstate(divide="ignore"):
        g = 2 * np.exp((2 * a - 1) * np.log(np.sin(f)) + (2 * b - 1) * np.log(np.cos(f))
                       + math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b))
    g[0] = 0 if a > .5 else g[1]
    h = f[1] - f[0]
    return h / 3 * (g[0] + g[-1] + 4 * g[1:-1:2].sum() + 2 * g[2:-1:2].sum())


def ph_untr(J, n, z, m=1.0):
    """(2.10): theta {1 + k ve/(q-1) [k/k* - 2]}, k = m (J-1)/n, k* = (J-3)/(n+2)"""
    k, ks = m * (J - 1) / n, (J - 3) / (n + 2)
    return (1 - z) ** 2 * (1 + k * n / (J - 1) * (k / ks - 2))


def ph_trunc(J, n, z, m=1.0):
    """(2.12), psi/(q-1)"""
    t, k, vu = 1 - z, m * (J - 1) / n, J - 1
    x = 1 / (1 + k * t)
    psi = ((1 - t) ** 2 * vu - 2 * k * t * t * n * ibeta(x, n / 2 + 1, vu / 2) - (1 - 2 * t) * vu * ibeta(x, n / 2, vu / 2 + 1)
           + t * t * k * k * n * (n + 2) / (vu - 2) * ibeta(x, n / 2 + 2, vu / 2 - 1))
    return psi / vu


ours = lambda J, n, z: (1 - z) ** 2 * 2 * (1 + (J - 1) / n) / (J - 3)
cut = lambda f, J: next((z for z in np.arange(.005, 1, .005) if f(z) < z * z), None)

print("1-2. J T case   z | untruncated: article 2, theirs | truncated: quadrature, theirs")
for J, T in ((6, 5), (10, 5), (30, 5), (4, 4)):
    for case, n in (("I", J * (T - 1)), ("C", (J - 1) * (T - 1))):
        for z in (.2, .5, .8):
            r = (ours(J, n, z), ph_untr(J, n, z), quad(J, n, z), ph_trunc(J, n, z))
            assert abs(r[0] - r[1]) < 1e-12 and abs(r[2] - r[3]) < 2e-5, r
            print(f"{J:4d} {T} {case:>4} {z:.1f} | {r[0]:.5f} {r[1]:.5f} | {r[2]:.5f} {r[3]:.5f}")

print("\n3. The untruncated ANOVA fit beats the cohort's own mean for every z iff n(J-5) > 2(J-1). Smallest T, by J:")
for J in range(5, 13):
    row = []
    for f in (lambda T: J * (T - 1), lambda T: (J - 1) * (T - 1)):
        row.append(next((T for T in range(2, 200) if f(T) * (J - 5) > 2 * (J - 1)), None))
    print(f"   J = {J:2d}: independent T >= {row[0]}, common part fitted T >= {row[1]}")
print("   check, truncated fit, max over z of excess(fit)/excess(own mean):",
      ", ".join(f"J={J},T={T}: {max(quad(J, J*(T-1), z)/(1-z)**2 for z in np.arange(.02, 1, .02)):.3f}" for J, T in ((4, 5), (5, 5), (6, 3), (7, 2), (10, 5))))

print("\n4. Independent cohorts, T = 5, truncated fits. Excess error E(z^-z)^2 S2, and z above which the fit beats the average")
for J in (6, 10, 30):
    n = J * 4
    ms = (("James-Stein", (J - 3) * n / ((J - 1) * (n + 2))), ("ANOVA", 1.0), ("ML", J / (J - 1)))
    for name, m in ms:
        print(f"   J={J:2d} {name:12s} m={m:.2f} | " + " ".join(f"z={z}: {quad(J, n, z, m):.4f}" for z in (.1, .2, .3, .5, .8))
              + f" | beats average from z = {cut(lambda z: quad(J, n, z, m), J):.2f}")
