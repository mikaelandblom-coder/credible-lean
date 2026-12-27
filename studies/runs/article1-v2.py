#!/usr/bin/env python3
"""Numbers new in version 2 of article 1 (paper/journal/v2/article.tex). Exact calculation, no simulation.

1. Figure 1: (a) two cohorts, best factor and own-data weight against rho; (b) the three cohorts of the
   example section, error of the best blend and of Buehlmann-Straub above the BLUP's, against rho.
2. Section 3: cost of cohort means against period data, one cohort growing 20 % a year.
3. Remark on ignoring correlation: tau^2 at the expected value of its estimate; two cohorts (formula) and
   a three-cohort instance above the bound of part (a).
4. Estimation: share of negative tau^2 estimates, balanced normal data, independent cohorts.
"""
import numpy as np

def blup(K, l):
    Ki = np.linalg.inv(K); one = np.ones(len(K)); b = Ki @ one / (one @ Ki @ one)
    return Ki @ l + (1 - one @ Ki @ l) * b, b

def mse(d, K, l, t): return d @ K @ d - 2 * d @ l + t

print("1a  z1 = 1/(2-4r), c1 = 1-(1-4r)/(19-8r); tau2=1, v=(1,16); singular at r=1/2")
for lo, hi in ((0, .44), (.56, 1.0001)):
    print("  z", " ".join(f"({r:.2f},{1/(2-4*r):.4f})" for r in np.arange(lo, hi, .02)))
print("  c", " ".join(f"({r:.2f},{1-(1-4*r)/(19-8*r):.4f})" for r in np.arange(0, 1.001, .05)))

def three(r, v=(.25, 1, 4), j=0, t=1.):
    v = np.array(v, float); s = np.sqrt(v); K = r * np.outer(s, s); np.fill_diagonal(K, v + t)
    l = np.zeros(3); l[j] = t; e = l / t
    d, b = blup(K, l); g = K[j, j] - b @ K @ b; z = (1 - b[j]) * t / g
    bs, _ = blup(np.diag(np.diag(K)), l)
    m = mse(d, K, l, t)
    return z, b, mse(z * e + (1 - z) * b, K, l, t) / m - 1, mse(bs, K, l, t) / m - 1
print("1b  excess over the BLUP in %, cohort 1, v=(1/4,1,4), tau2=1")
R = np.arange(0, .951, .05)
print("  blend", " ".join(f"({r:.2f},{100*three(r)[2]:.2f})" for r in R))
print("  BS   ", " ".join(f"({r:.2f},{100*three(r)[3]:.2f})" for r in R))
print("  r=0.8, cohorts 1,2,3:", [tuple(round(100 * x, 1) for x in three(.8, j=j)[2:]) for j in range(3)])

print("2   cost of cohort means, tau2=sigma2=1, w1=1.2^(t-1), w2=1, T=5, (M2); % of the period-data BLUP's error")
def cells(r, w):
    J, T = w.shape; n = J * T; C = np.zeros((n, n)); A = np.zeros((J, n))
    for i in range(J):
        A[i, i*T:(i+1)*T] = w[i] / w[i].sum()
        for k in range(J):
            C[i*T:(i+1)*T, k*T:(k+1)*T] = (i == k) + np.diag((1 if i == k else r) / np.sqrt(w[i] * w[k]))
    out = []
    for j in range(J):
        l = np.repeat(np.eye(J)[j], T); d, _ = blup(C, l)
        L = np.eye(J)[j]; K = A @ C @ A.T; D, _ = blup(K, L)
        out.append(100 * (mse(D, K, L, 1) / mse(d, C, l, 1) - 1))
    return out
w = np.array([1.2 ** np.arange(5), np.ones(5)])
for r in (0, .3, .6, .9): print(f"  r={r}: growing {cells(r, w)[0]:.3f}, flat {cells(r, w)[1]:.3f}")
wp = np.array([[1, 2, 3.], [2, 4, 6]]); print("  proportional volumes, r=.9:", np.round(cells(.9, wp), 9))

print("3   BS with tau2 replaced by tau2 - cbar, target cohort 1")
def expfit(v, r, t, j=0):
    v = np.array(v, float); J = len(v); s = np.sqrt(v); N = r * np.outer(s, s); np.fill_diagonal(N, v)
    w = 1 / v; W = np.outer(w, w); np.fill_diagonal(W, 0); cb = (W * N).sum() / W.sum()
    tt = max(t - cb, 0); l = t * np.eye(J)[j]
    d, _ = blup(np.diag(v + tt), tt * np.eye(J)[j]); K = N + t * np.eye(J); o, _ = blup(K, l)
    C = N / np.outer(s, s); e = np.linalg.eigvalsh(C); bound = (e[0] + e[-1])**2 / (4 * e[0] * e[-1])
    return cb, mse(d, K, l, t) / mse(o, K, l, t), bound
bad = 0; rng = np.random.default_rng(1)
for _ in range(20000):
    v = np.exp(rng.normal(size=2) * 2); r = rng.uniform(-.99, .99); t = np.exp(rng.normal() * 2)
    cb, q, B = expfit(v, r, t); 
    if t > cb: bad = max(bad, abs(q - 1 - r*r*v[1] / (2*t + (1-r*r)*v[1])) / q)
    assert q <= B * (1 + 1e-9), (v, r, t, q, B)
print(f"  two cohorts: formula 1+r^2 v2/(2t+(1-r^2)v2) holds, largest relative error {bad:.1e}; also cut at 0 never above 1/(1-r^2) in 20000 draws")
best = (0,)
for a in (1, 2, 5, 10, 20, 50, 100, 1000):
    for c in (1, 2, 5, 10, 20, 50, 100, 1000, 10000):
        v = (1, a, c); cb = expfit(v, .5, 1)[0]; q = expfit(v, .5, cb)
        best = max(best, (q[1], v, cb, q[2]))
print("  three cohorts, r=.5, tau2=cbar, best of a 72-point grid:", best)
for v in ((1, 1, 100), (1, 10, 1000), (1, 5, 100)):
    cb = expfit(v, .5, 1)[0]; print("  ", v, "cbar", round(cb, 4), [(t, round(expfit(v, .5, t)[1], 4)) for t in (round(cb, 2), 1)], "bound", expfit(v, .5, 1)[2])

print("4   P(tau2-hat<0), J=3, T=5: 1-(1+(1-z)/6)^-6")
print("  ", [(z, round(1 - (1 + (1 - z) / 6) ** -6, 3)) for z in (.1, .2, .5, .8)])
rng = np.random.default_rng(2)
for z in (.2, .5):  # check of the closed form by drawing, not a claim
    n = 400000; s2 = 5 * (1 - z) / z
    msb = 5 * (1 + s2 / 5) * rng.chisquare(2, n) / 2; msw = s2 * rng.chisquare(12, n) / 12
    print("   drawn", z, round((msb < msw).mean(), 3))
