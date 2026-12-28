"""S263: skewed claims, one very small cohort among many independent ones: does the border 0.84 hold for it? And S262's example in the unit of article 2, Theorem 5.2.

PROTOCOL, committed before this script's saved run (2026-12-28), but NOT blind. A `sceptic` review of article 2 found the case; its scratch code gave price/gain 1.49, 1.93, 2.24 (100, 300, 1000 cohorts), my separate
  scratch code 1.61, 1.98, 2.22 (100, 1000, 3000 cohorts) and 0.71 for normal data (100 cohorts). So part A is a record of a counterexample found by a search, on new draws. Part B's numbers are S262's in another unit.
A. World. J independent cohorts, known noise variances 1/w, normal levels with variance tau^2 = h s, s the actual sd of tau2hat (Q = P^2/tr P^2), h = 1. Half the cohorts have w = 0.1, half w = 1.
  Laws of the noise: 'mixed' (gamma, skewness 2.8, in the small half; normal in the large half), 'gamma' (gamma in all), 'normal'. Target: a further cohort whose volume tends to zero, so its rate is the
  portfolio mean estimated with the fitted tau^2: m(t) = sum g x / sum g, g = w/(1 + t w). Best rule m(tau^2), average m(0) (weights w). Its own level and noise are independent of all this.
  PRIMARY: price/gain = [E D^2 + 2 E D (m(tau^2) - mu)] / E (m(0) - m(tau^2))^2, D = m(tau2hat+) - m(tau^2). The limit for normal data is rho(1) = 0.76. Border 0.84 means: below 1 at h = 1.
  Against the claim "it can fail for one cohort": 'mixed' below 1, or within two standard errors of 1, at 1000 and 3000 cohorts.
B. S262's equal cohorts (gamma levels and noise, skewness 2.8, noise variance 1), prices divided by s^2 sum pi_j^2 (the theorem's unit) and not by s^2 v^2. Fit, 5 % test with the robust standard error, average.
Nothing else is tried here; the code was tried with other seeds and a sixtieth to an eighth of the draws. Run: python3 studies/runs/tiny-cohort.py (under a minute on four cores).
"""
import os
os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np
from math import sqrt, erf, exp, pi
from multiprocessing import Pool
SK = 2.8; A = 4/SK**2; G4 = 6/A


def gam(r, n): return (r.standard_gamma(A, n) - A)/sqrt(A)


def tiny(a):
    J, law, N, seed = a
    r = np.random.default_rng([26300, seed]); H = J//2; w = np.where(np.arange(J) < H, .1, 1.); W = w.sum()
    P = np.diag(w) - np.outer(w, w)/W; S2 = np.trace(P@P); Q = P@P/S2; off = np.trace(P)/S2
    k4 = np.where((np.arange(J) < H) & (law != 'normal') | (law == 'gamma'), G4, 0.)/w**2
    t = 0.
    QQ = Q*Q; c4 = (np.diag(Q)**2*k4).sum()
    for _ in range(100): K = t + 1/w; t = sqrt(2*K@QQ@K + c4)     # h = 1
    g = w/(1 + t*w); b = g/g.sum(); d = -g*g/g.sum(); d -= b*d.sum(); known = 2*(np.diag(Q)*d*b*k4).sum()
    acc = []; done = 0
    while done < N:
        n = min(N - done, int(8e6//J)); done += n
        e = r.standard_normal((n, J))
        if law != 'normal': e[:, :H] = gam(r, (n, H))
        if law == 'gamma': e[:, H:] = gam(r, (n, J - H))
        x = sqrt(t)*r.standard_normal((n, J)) + e/np.sqrt(w)
        px = w*x - (x@w)[:, None]*w/W; th = (px**2).sum(1)/S2 - off; e0 = x@b
        G = w/(1 + np.maximum(th, 0)[:, None]*w); D = (G*x).sum(1)/G.sum(1) - e0
        # control variate (th - t)(d'x)(b'x), whose mean is exactly sum Q_jj d_j b_j kappa4_j
        acc.append(np.stack([D*D, 2*D*e0 - 2*(th - t)*(x@d)*e0 + known, (x@w/W - e0)**2]))
    o = np.concatenate(acc, 1); q = o[2].mean(); s = (o[0] + o[1]).std()/sqrt(N)/q
    return f"A {law:6s} J={J:5d} draws={N:7d} tau2={t:.3f} | price/gain {(o[0].mean()+o[1].mean())/q:.2f} (se {s:.2f}) | squared distance {o[0].mean()/q:.2f}, cross term {o[1].mean()/q:+.2f}"


def equal(a):
    J, h, N, seed = a
    r = np.random.default_rng([26301, seed]); t = 0.
    for _ in range(300): t = h*sqrt((2*(1 + t)**2 + G4*(1 + t*t))/J)
    s = t/h; acc = []; done = 0
    while done < N:
        n = min(N - done, int(8e6//J)); done += n
        L = sqrt(t)*gam(r, (n, J)); x = L + gam(r, (n, J)); m = x.mean(1, keepdims=True); d = x - m
        v = (d*d).sum(1)/(J - 1); th = np.maximum(v - 1, 0)
        sh = np.sqrt(((d*d - 1 - th[:, None])**2).sum(1))/J
        best = ((m + t/(1 + t)*d - L)**2).sum(1)
        acc.append(np.stack([((m + (z/(1 + z))[:, None]*d - L)**2).sum(1) - best for z in (th, th*(v - 1 > 1.645*sh), 0*th)]))
    o = np.concatenate(acc, 1)/(s*s*J); mu, se = o.mean(1), o.std(1)/sqrt(N)
    return f"B equal J={J:5d} h={h} draws={N} tau2={t:.3f} | " + ", ".join(f"{k} {a:.2f} ({b:.2f})" for k, a, b in zip(('fit', '5 % test', 'average'), mu, se))


def job(x): return x[0](x[1])


if __name__ == '__main__':
    F = lambda x: .5*(1 + erf(x/sqrt(2)))
    for h in (.25, 1.): print(f"limits for normal data, h={h}: fit {h*h*F(-h) + F(h) - h*exp(-h*h/2)/sqrt(2*pi):.2f}, average {h*h:.2f}")
    jobs = [(tiny, (J, l, N, i)) for i, (J, l, N) in enumerate([(3000, 'mixed', 45000), (1000, 'mixed', 120000), (1000, 'gamma', 120000), (1000, 'normal', 60000), (100, 'mixed', 600000), (100, 'gamma', 600000), (100, 'normal', 300000)])]
    jobs += [(equal, (J, h, N, i)) for i, (J, h, N) in enumerate([(J, h, N) for h in (.25, 1.) for J, N in ((100, 60000), (1000, 12000), (10000, 1600))])]
    with Pool(4) as p:
        for l in p.map(job, jobs, chunksize=1): print(l)
