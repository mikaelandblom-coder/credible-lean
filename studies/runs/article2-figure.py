# Figure 1 of article 2 (paper/journal/a2/article.tex): the threshold 0.84 in the limit, and the exact ratio for few cohorts.
# Exact calculation, no simulation. Limit: rho(h) of Theorem 4.1. Few cohorts: balanced, independent, normal data, T = 5
# periods, case (I) of Section 6: quadrature over the F ratio as in S206 (test-first.py); h = tau^2/sd(tau^2-hat) from
# Var(S^2 - D) = 2s^2/(J-1) + 2v^2/n, s = tau^2 + v, n = J(T-1). Also rechecks the numbers of the abstract and Section 1.
# Run: python3 studies/runs/article2-figure.py > studies/runs/article2-figure.out.txt  (seconds)
import math
import numpy as np
from math import lgamma

T = 5
phi = lambda x: math.exp(-x * x / 2) / math.sqrt(2 * math.pi)
Phi = lambda x: .5 * math.erfc(-x / math.sqrt(2))
rho = lambda h: h * h * Phi(-h) + Phi(h) - h * phi(h)


def bisect(g, lo, hi):                          # g increasing through zero
    for _ in range(60):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if g(m) < 0 else (lo, m)
    return lo


def excess(J):                                  # price of q in units of tau^2, q a function of the data
    n = J * (T - 1); a, b = (J - 1) / 2, n / 2
    x = (np.arange(400000) + .5) / 400000
    w = np.exp((a - 1) * np.log(x) + (b - 1) * np.log1p(-x) + lgamma(a + b) - lgamma(a) - lgamma(b)); w /= w.sum()
    F0 = (x / (J - 1)) / ((1 - x) / n); S2 = x * 2 * (a + b) / (J - 1)
    crit5 = F0[np.searchsorted(np.cumsum(w), .95)]
    def ex(z, rule):
        F = F0 / (1 - z); q = np.maximum(1 - 1 / F, 0)
        if rule == "average": q = 0 * F
        if rule == "test5": q = np.where(F > crit5, q, 0)
        return (J - 1) / J * float((w * (q - z) ** 2 * S2).sum()) / z
    return ex


h_of_z = lambda z, J: (z / (1 - z)) / math.sqrt(2 / (1 - z) ** 2 / (J - 1) + 2 / (J * (T - 1)))
known = lambda z, J: (1 - z) * (1 + (1 - z) / (J * z))

hs = bisect(lambda h: h * h - rho(h), .1, 3)
print(f"limit threshold h* = {hs:.5f}, rho(h*) = {rho(hs):.5f}")
print("\npanel A, limit: h | price rho(h) | price of the average h^2")
for i in range(0, 31):
    h = i * .05
    print(f"{h:.2f} {rho(h):.5f} {h * h:.5f}")
print("\npanel B, price over gain: h | 6 cohorts | 30 cohorts | 100 cohorts | limit")
Js = (6, 30, 100); ex = {J: excess(J) for J in Js + (10,)}
def ratio(h, J):
    z = bisect(lambda z: h_of_z(z, J) - h, 1e-6, 1 - 1e-6)
    return ex[J](z, "fit") / ex[J](z, "average")
for i in range(6, 31):
    h = i * .05
    print(f"{h:.2f} " + " ".join(f"{ratio(h, J):.5f}" for J in Js) + f" {rho(h) / h / h:.5f}")
print("\nborder (ratio one): J | z | h")
for J in (6, 10, 30, 100):
    z = bisect(lambda z: ex[J](z, "average") - ex[J](z, "fit"), .01, .9)
    print(f"{J:3d} | {z:.4f} | {h_of_z(z, J):.4f}")
print("\nabstract and Section 1")
for z in (.2, .5):
    print(f"J = 10, z = {z}: gain {ex[10](z, 'average'):.4f}, price {ex[10](z, 'fit'):.4f} (units of tau^2)")
e = ex[6]; err = lambda z, r: known(z, 6) + e(z, r)
Z = np.arange(.01, .96, .01); r = [err(z, "test5") / err(z, "fit") - 1 for z in Z]
print(f"J = 6: largest extra error of the 5% test over always fitting {100 * max(r):.2f} % at z = {Z[int(np.argmax(r))]:.2f}")
print(f"J = 6: the 5% test is better below z = {bisect(lambda z: e(z, 'test5') - e(z, 'fit'), .01, .6):.4f}")
z = 1e-4
print(f"J = 6, z -> 0: always fitting over the average +{100 * (err(z, 'fit') / err(z, 'average') - 1):.2f} %, 5% test over the average +{100 * (err(z, 'test5') / err(z, 'average') - 1):.2f} %")
