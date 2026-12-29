"""S267 PROTOCOL, part 1 of 2 (part 2: switch-pulled-noise.js). Written and committed before either was run with output shown (2026-12-29).
The third case of S266: each cohort's own noise variance PULLED towards the pooled one, s2_j = Z own_j + (1 - Z) pooled, as the package's default
corrBS/3 does. Here: equal volumes, T years, many cohorts, no correlation fitted. With equal volumes the package's weight is Z = b/(b + A(c^2 + b)), A = 2/(T-1),
c the pooled variance, b = mean((own - c)^2 - A c^2)/(1 + A) cut at 0; it cannot tell a spread of the true variances from heavy tails of the claims.
Seen before: S266 (Z = 0 and Z = 1). Nothing of the pulled fit.
BY HAND BEFORE THE RUN. phi = 1/(Z s + 1 - Z), s = own/true pooled.
 (i) Normal claims and equal true variances: Z -> 0, limits as with one scale, border 0.84.
 (ii) Otherwise Z tends to a constant > 0. The one-step MINQUE tau^2 is then off by a constant (its weights carry the own variance), and with skewed claims so is the
   fit's own average: at every fixed h price/gain leaves 0.76, and tends to infinity (positive error or skewed own average) or to at least 1 (tau^2 cut to 0).
 (iii) tau^2 by eq. (39) (weights from volume) and rates shifted to keep the total: the limit is finite, (b E H+^2 - 2 a h E H+ + h^2)/h^2, a = E phi (plus the level part), b = E eps^2 phi^2.
PRINTED. A: one draw of 10^6 cohorts as the limit: Z, the average's error, the MINQUE error at tau^2 = 0, b/a, and the smallest credibility factor z = tau^2/(tau^2 + v) above which
 the fit beats the volume average (bisection; tau^2 as the fit's own limit). B: price/gain at h = 1, J = 100, 1000, 10000 (the average: 1).
WORLDS: T = 5, 10; normal, gamma (cell skewness 2.8), gamma skewness 1; true variances equal, or 0.5 and 1.5 at random. Levels normal.
AGAINST: (i) price/gain of the pulled fit at J = 10000 not nearer 0.76 than 0.15; (ii) price/gain of the default form with skewed claims not growing from J = 1000 to 10000.
numpy; seeds (267, part, configuration).
"""
import os, sys
os.environ["OMP_NUM_THREADS"] = "1"
from multiprocessing import Pool
import numpy as np
from math import erf, exp, pi, sqrt
QUICK = len(sys.argv) > 1 and sys.argv[1] == 'quick'
Phi = lambda x: .5*(1+erf(x/sqrt(2))); ph = lambda x: exp(-x*x/2)/sqrt(2*pi)
def stats(r, shape, T, sk, differ):
    """noise of the mean (variance sg) and own variance estimate per cohort, in units of the pooled variance of a mean"""
    sg = np.where(r.random(shape) < .5, .5, 1.5) if differ else np.ones(shape)
    if sk: a = 4/sk**2; z = (r.standard_gamma(a, shape+(T,))-a)/sqrt(a)
    else: z = r.standard_normal(shape+(T,))
    e = z.mean(-1)*sqrt(T); own = ((z*z).sum(-1)-e*e)/(T-1)
    return e*np.sqrt(sg), own*sg, sg
def weight(own, T):
    c = own.mean(-1, keepdims=True); A = 2/(T-1)
    b = np.maximum(((own-c)**2-A*c*c).mean(-1, keepdims=True)/(1+A), 0); return b/(b+A*(c*c+b)), c
def tau39(x, c): return ((x-x.mean(-1, keepdims=True))**2).sum(-1, keepdims=True)/(x.shape[-1]-1)-c
def minque(x, v, t0):
    g = 1/(v+t0); G = g.sum(-1, keepdims=True); S = (g*g).sum(-1, keepdims=True); m = (g*x).sum(-1, keepdims=True)/G
    d = g*g-2*g**3/G+g*g*S/G**2
    return ((g*(x-m))**2-d*v).sum(-1, keepdims=True)/d.sum(-1, keepdims=True)
def rate(x, v, t, vol=False):
    g = np.ones_like(v) if vol else 1/(v+t); m = (g*x).sum(-1, keepdims=True)/g.sum(-1, keepdims=True); return m+t/(t+v)*(x-m)
keep = lambda p, x: p+(x-p).mean(-1, keepdims=True)
def fits(x, own, T):
    Z, c = weight(own, T); v = Z*own+(1-Z)*c; t0 = np.maximum(tau39(x, c), 0); tm = np.maximum(minque(x, v, t0), 0)
    p = rate(x, v, tm); q = rate(x, v, t0)
    return dict(one=rate(x, c*np.ones_like(x), t0), default=p, default_kept=keep(p, x), eq39=q, eq39_kept=keep(q, x))
def limit(r, T, sk, differ):
    n = 20000 if QUICK else 1000000; e, own, sg = stats(r, (n,), T, sk, differ); L = r.standard_normal(n); Z, c = weight(own, T); v = Z*own+(1-Z)*c; f = 1/v
    head = f"Z {Z[0]:.2f}, own average off by {(e*f).mean()/f.mean():+.3f} sd of a mean, MINQUE off by {minque(e, v, 0.)[0]:+.3f}, b/a {(e*e*f*f).mean()/f.mean():.2f}"
    out = []
    for k in ('one', 'default', 'default_kept', 'eq39_kept'):
        lo, hi = 0., .95                                                    # one draw is its own limit: error of the fit against tau^2 = that of the average
        for _ in range(4 if QUICK else 13):
            z = (lo+hi)/2; t = z/(1-z); l = sqrt(t)*L
            if ((fits(l+e, own, T)[k]-l)**2).mean() > (l**2).mean(): lo = z
            else: hi = z
        out.append(f"{k} {hi:.2f}")
    return head + " | border z: " + ", ".join(out)
def finite(r, J, T, sk, differ):
    R = 50 if QUICK else {100: 20000, 1000: 8000, 10000: 2000}[J]; h = 1.; t = 0.; k4 = 1.5*sk*sk
    for _ in range(300): s = sqrt(2*((t+1)**2+1/(T-1)+.25*differ*(1+1/(T-1)))/J); t = h*s         # equal volumes: kurtosis drops out; levels normal
    res = []; done = 0
    while done < R:
        n = min(R-done, max(1, int(6e5//(J*T)))); done += n
        e, own, sg = stats(r, (n, J), T, sk, differ); L = sqrt(t)*r.standard_normal((n, J)); x = L+e; av = x.mean(-1, keepdims=True); best = rate(x, sg, t)
        base = ((av-L)**2).sum(-1); f = fits(x, own, T)
        res.append(np.array([((p-L)**2).sum(-1)-base for p in f.values()]+[((av-best)**2).sum(-1)]).T)
    o = np.concatenate(res); g = o[:, -1].mean(); q = [1+o[:, i].mean()/g for i in range(len(f))]
    return f"z {t/(1+t):.2f} | " + " ".join(f"{k} {a:.2f} ({(o[:, i]-(a-1)*o[:, -1]).std()/sqrt(len(o))/g:.2f})" for i, (k, a) in enumerate(zip(f, q)))
def job(a): i, p, args = a; return (limit, finite)[p](np.random.default_rng([267, p, i]), *args)
if __name__ == '__main__':
    W = [(T, sk, d) for T in (5, 10) for sk in (0, 1., 2.8) for d in (False, True)]
    lab = lambda T, sk, d: f"T={T} {'normal' if not sk else f'gamma skewness {sk}'}, true variances {'0.5 or 1.5' if d else 'equal'}"
    A = [(i, 0, w) for i, w in enumerate(W)]; B = [(100*i+k, 1, (J,)+w) for i, w in enumerate(W) for k, J in enumerate((100, 1000, 10000))]
    jobs = sorted(A+B, key=lambda j: -j[2][0] if j[1] else -1e9)
    with Pool(4) as pool: res = dict(zip(((j[1], j[0]) for j in jobs), pool.map(job, jobs, chunksize=1)))
    print("A. The limit of many cohorts")
    for i, _, w in A: print(f"{lab(*w)}: {res[0, i]}")
    print("B. price/gain at h = 1 (average 1; one common variance, known pattern: limit 0.76)")
    for i, _, w in B: print(f"{lab(*w[1:])}, J={w[0]:5d}: {res[1, i]}")
