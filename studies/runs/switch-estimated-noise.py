"""S266 PROTOCOL (written and committed before the first run that shows results). Always fit, or test first, and
the border 0.84, when the noise variances are estimated from the same skewed claims (after S262, S263; article 2, open question 1).
Seen before: S262 and S263 (known variances). Nothing of this study; the script was only started once with output thrown away.
QUESTION. Many independent cohorts, T years each. Price = mse(rule) - mse(best rule), summed by volume.
 h = tau^2/s, s the ACTUAL sd of the fitted tau^2 (noise estimate inserted; formula below, checked against the simulated sd).
CLAIMS DERIVED BY HAND BEFORE THE RUN (notes/switch-estimated-noise.md):
 1 COMMON SCALE (Buhlmann-Straub: one sigma^2 per unit of volume, pooled from the residuals of the same claims):
   as with known variances: price/(s^2 S2) -> rho(h) for always fitting, h^2 average, rho_c(h) test at c; border 0.84.
   Balanced design: the claims' kurtosis drops out of s, so the normal-formula test has the right level too.
 2 OWN VARIANCE PER COHORT in the factor and in the fit's average, T fixed:
   own factors, average weighted by volume, normal data, d = T-1 > 4, equal volumes: price/gain -> (b E H+^2 - 2 a h E H+ + h^2)/h^2,
   a = d/(d-2), b = d^2/((d-2)(d-4)), H = h + Z. Above 1 for EVERY h if d <= 8 (T <= 9). d <= 4: grows without bound.
   Skewed claims and the fit's own (inverse-variance) average: price/gain grows like J, whatever h.
 3 UNEQUAL TRUE SCALES, pooled sigma^2 in the rule: if sigma_j^2 is unrelated to volume the limit is as in 1; if large cohorts
   are noisier per unit, the pooled tau^2 is biased by more than s and price/gain grows; taking off each cohort's OWN
   noise estimate in tau^2 only (pooled sigma^2 in the factors) removes the bias. Limit then (r E H+^2 - 2h E H+ + h^2)/h^2,
   r = sum w^2 sigma_j^2 / (sigma^2 sum w^2), sigma^2 the pooled one; here r is printed.
 4 ONE VERY SMALL COHORT, common scale estimated, S263's world: its border can still fail (sign of the cross term as in S263).
WORLDS. Noise per cell gamma (skewness 2.8) or normal; levels gamma with skewness 2.8 (normal if the noise is), T = 5 unless said.
 Part 1: volumes equal; 1:10 (log-even); 1:10 with year shares .4 .3 .15 .1 .05. J 30, 100, 1000, 10000; h .25 .5 .84 1 1.5; gamma.
 Part 2: equal volumes, normal and gamma, T 5, 9, 20; J 100, 1000, 10000; h 1, 2.
 Part 3: volumes 1:10, gamma, sigma_j^2 = .5 or 1.5: alternating, small half noisier, large half noisier. J 100, 1000, 10000; h 1.
 Part 4: half the cohorts noise variance 10 with gamma noise (cell skewness 2.8 sqrt(5), so that the mean has 2.8 as in S263), half 1 normal, normal levels; target of volume 0. J 100, 1000, 3000; h 1.
PRIMARY. Part 1: price of always fitting, average and robust 5 % test (c = 1.645) in units s^2 S2 against the limits.
 Part 2 and 3: price/gain of each fit against 1. All with simulation se.
WHAT COUNTS AGAINST. 1: at J = 10000 a price further from its limit than at J = 1000 by more than 2 se, or, at h = 1 or 1.5, fit not
 below both average and test, or at h = .25 test not below fit. 2: normal, T = 5 or 9, J = 10000: own factors at or below 1; or gamma with own average not
 growing with J. 3: ratio of the repaired fit not moving to its limit; pooled not above 1 for noisier large cohorts at J = 10000.
 4: no expectation of size; reported as it is.
Everything run is printed. Seeds: (266, part, configuration). Replications: R(J) below, fixed. numpy only.
CHANGED BEFORE ANY RESULT WAS SEEN: configurations run in parallel, each with its own seed (the first start, one core, was stopped unread).
"""
import os, sys
os.environ["OMP_NUM_THREADS"] = "1"
from multiprocessing import Pool
import numpy as np
from math import erf, exp, pi, sqrt
C = 1.645; SK = 2.8
QUICK = len(sys.argv) > 1 and sys.argv[1] == 'quick'
R = {30: 40000, 100: 40000, 1000: 12000, 3000: 6000, 10000: 3000}
Phi = lambda x: .5*(1+erf(x/sqrt(2))); phi = lambda x: exp(-x*x/2)/sqrt(2*pi)
m1 = lambda h: h*Phi(h)+phi(h); m2 = lambda h: (1+h*h)*Phi(h)+h*phi(h)      # E H+, E H+^2
rho = lambda h: m2(h)-2*h*m1(h)+h*h
def rhoc(h): d = C-h; return h*h*Phi(d)+Phi(-d)+d*phi(d)
def gen(r, shape, sk):
    if sk == 0: return r.standard_normal(shape)
    a = 4/sk**2; return (r.standard_gamma(a, shape)-a)/sqrt(a)
def design(w):
    W, S2, S3 = w.sum(), (w*w).sum(), (w**3).sum()
    return W, S2, W-S2/W, S2-2*S3/W+S2*S2/W**2                              # tr P, tr P^2 at sigma^2 = 1
def true_sd(w, g, sig2, kn, kl, h, own):
    """actual sd of tau^2 (centring ignored, large J), tau^2 = h s; own: each cohort's own noise taken off"""
    J, T = g.shape; W, S2, tP, tP2 = design(w); q = w*w/tP2
    c = (w-2*w*w/W+S2*w/W**2)/tP2/(T-1) if own else np.full(J, tP/tP2/(J*(T-1)))
    t = 0.
    for _ in range(300):
        # variables (L, z_1..z_T): x = sqrt(t) L + sqrt(sig2/w) g.z ; R = sig2 (z'z - (g.z)^2)
        n2 = q*q*(t+sig2/w)**2 + (c*sig2)**2*(T-1)                         # squared Frobenius norm (the two parts are orthogonal)
        dz = (q*sig2/w)[:, None]*g*g - (c*sig2)[:, None]*(1-g*g)
        s = sqrt((2*n2 + kl*(q*t)**2 + (kn[:, None]*dz**2).sum(1)).sum()); t = h*s
    return s
def pred(x, v, t, lev=None):
    """BLUP with noise variances v, level variance t (n,1); lev: weights of the average, None = its own"""
    g = 1/(t+v) if lev is None else lev
    m = (x*g).sum(1, keepdims=True)/(g.sum(1, keepdims=True) if g.ndim == 2 else g.sum())
    return m + t/(t+v)*(x-m)
def sim(r, w, share, sig2, skn, skl, h, reps, own_tau=False, rules=('fit',), target=False):
    J = len(w); T = share.shape[-1]; g = np.sqrt(np.broadcast_to(share, (J, T)))
    W, S2, tP, tP2 = design(w); sk = np.broadcast_to(np.asarray(skn, float), (J,))
    s = true_sd(w, g, sig2, 1.5*sk**2, 1.5*skl**2, h, own_tau); t = h*s; sbar = sig2.mean()
    out, sds = [], []; B = max(1, int(6e5//(J*T))); done = 0
    q = w*w/tP2; ck = (w-2*w*w/W+S2*w/W**2)/tP2/(T-1)
    while done < reps:
        n = min(B, reps-done); done += n
        z = np.empty((n, J, T))
        for v in np.unique(sk): i = np.flatnonzero(sk == v); z[:, i] = gen(r, (n, len(i), T), v)
        L = sqrt(t)*gen(r, (n, J), skl); gz = (z*g).sum(2)
        x = L + np.sqrt(sig2/w)*gz; Rj = sig2*((z*z).sum(2)-gz**2)
        s2 = Rj.sum(1, keepdims=True)/(J*(T-1)); xb = (x@w)[:, None]/W; d2 = (x-xb)**2
        noise = Rj@ck if own_tau else s2[:, 0]*tP/tP2
        th = d2@q - noise; A = np.maximum(th, 0)[:, None]; sds.append((th-t)/s)
        cj = Rj*ck-s2*(T-1)*ck if own_tau else (Rj-(T-1)*s2)*tP/tP2/(J*(T-1))
        sR = np.sqrt(((q*(d2-A-s2/w)-cj)**2).sum(1, keepdims=True))
        sN = np.sqrt((2*(q*(A+s2/w))**2).sum(1, keepdims=True)+2/(J*(T-1))*(s2*tP/tP2)**2)
        th = th[:, None]
        if target:                                                          # volume 0: rate = the fitted average, own level independent
            def lev(tt, v): gg = 1/(tt+v); return (x*gg).sum(1)/(gg.sum(1) if gg.ndim == 2 else gg.sum())
            best = lev(np.full((n, 1), t), sig2/w); av = xb[:, 0]; f = lev(A, s2/w)
            D = f-best; out.append(np.array([D*D+2*D*best, (av-best)**2]).T); continue   # (av - best) is uncorrelated with best's error
        best = pred(x, sbar/w, t); e = best-L; vo = Rj/(T-1)/w
        cand = dict(avg=lambda: np.broadcast_to(xb, x.shape), fit=lambda: pred(x, s2/w, A), testR=lambda: pred(x, s2/w, A*(th > C*sR)),
                    testN=lambda: pred(x, s2/w, A*(th > C*sN)), ownfac=lambda: pred(x, vo, A, w), own=lambda: pred(x, vo, A),
                    ownkeep=lambda: (lambda p: p+xb-(p@w)[:, None]/W)(pred(x, vo, A)),
                    owntest=lambda: np.where(th > C*sR, pred(x, vo, A), xb))
        o = []
        for k in rules: y = cand[k]()-best; o.append((y*y+2*y*e)@w/sbar)
        out.append(np.array(o).T)
    out = np.concatenate(out); sd = np.concatenate(sds).std()
    return out.mean(0), out.std(0)/sqrt(len(out)), sd, s, out
def ratio(o, i, k):                                                        # mean_i/mean_k with delta-method se
    a, b = o[:, i], o[:, k]; q = a.mean()/b.mean(); return q, (a-q*b).std()/sqrt(len(a))/abs(b.mean())
N = lambda J: 50 if QUICK else R[J]
JS = (30, 100) if QUICK else (30, 100, 1000, 10000)
even = lambda T: np.full((1, T), 1/T)
def part1(r, J, name, sp, sh, h):
    w = np.exp(np.linspace(0, np.log(sp), J)); ru = ('fit', 'avg', 'testR', 'testN')
    m, e, sd, s, o = sim(r, w, sh, np.ones(J), SK, SK, h, N(J), rules=ru); u = s*s*(w*w).sum(); q, qe = ratio(o, 0, 1)
    d = o[:, 2]-o[:, 0]
    return " ".join(f"{k} {a/u:.3f} ({b/u:.3f})" for k, a, b in zip(ru, m, e)) + f" | fit/avg {q:.2f} ({qe:.2f}) | testR-fit {d.mean()/u:+.3f} ({d.std()/sqrt(len(d))/u:.3f}) | sd check {sd:.2f}"
def part2(r, J, sk, T, h):
    ru = ('fit', 'ownfac', 'own', 'ownkeep', 'owntest', 'avg')
    m, e, sd, s, o = sim(r, np.ones(J), even(T), np.ones(J), sk, sk, h, N(J), rules=ru)
    return " ".join("%s %.2f (%.2f)" % ((k,)+ratio(o, i, 5)) for i, k in enumerate(ru[:5])) + f" | sd check {sd:.2f}"
def part3(r, J, name):
    w = np.exp(np.linspace(0, np.log(10), J)); i = np.arange(J); h = 1.; res = []
    s2 = {"u": np.where(i % 2, .5, 1.5), "s": np.where(i < J//2, 1.5, .5), "l": np.where(i < J//2, .5, 1.5)}[name[0]]
    rr = (w*w*s2).sum()/(s2.mean()*(w*w).sum())
    for own in (False, True):
        m, e, sd, s, o = sim(r, w, even(5), s2, SK, SK, h, N(J), own_tau=own, rules=('fit', 'testR', 'avg'))
        res.append("%s: fit %.2f (%.2f)" % (("pooled", "own noise taken off")[own], *ratio(o, 0, 2)) + " test %.2f (%.2f)" % ratio(o, 1, 2) + f" sd check {sd:.2f}")
    return f"r={rr:.2f}, LIMIT repaired {(rr*m2(h)-2*h*m1(h)+h*h)/h/h:.2f} | " + " | ".join(res)
def part4(r, J, k):
    w = np.r_[np.full(J//2, .1), np.ones(J-J//2)]
    m, e, sd, s, o = sim(r, w, even(5), np.ones(J), np.r_[np.full(J//2, k), np.zeros(J-J//2)], 0., 1., N(J)*(1 if QUICK else 5), target=True)
    return "%.2f (%.2f)" % ratio(o, 0, 1) + f" | sd check {sd:.2f}"
def job(a):
    p, i, args = a; return (part1, part2, part3, part4)[p-1](np.random.default_rng([266, p, i]), *args)
def plan():
    """(headline, part, args) in print order"""
    out = [("PART 1 common scale; unit s^2 S2, S2 = sum (w/sigma^2)^2", 0, None)]
    for name, sp, sh in (("equal", 1, even(5)), ("1:10", 10, even(5)), ("1:10, uneven years", 10, np.array([[.4, .3, .15, .1, .05]]))):
        for h in (.25, .5, .84, 1., 1.5):
            out.append((f"volumes {name}, h={h}: LIMIT fit {rho(h):.2f} avg {h*h:.2f} test {rhoc(h):.2f}", 0, None))
            out += [(f"  J={J:5d} ", 1, (J, name, sp, sh, h)) for J in JS]
    out.append(("PART 2 own variance per cohort, equal volumes; price/gain", 0, None))
    for sk in (0, SK):
        for T in (5, 9, 20):
            d = T-1; a, b = d/(d-2), (d*d/((d-2)*(d-4)) if d > 4 else float('inf'))
            for h in (1., 2.):
                out.append((f"{'normal' if sk == 0 else 'gamma'} T={T} h={h}: LIMIT fit {rho(h)/h/h:.2f}, ownfac (normal) {(b*m2(h)-2*a*h*m1(h)+h*h)/h/h:.2f}", 0, None))
                out += [(f"  J={J:5d} ", 2, (J, sk, T, h)) for J in JS[1:]]
    out.append(("PART 3 unequal true scales; price/gain at h = 1", 0, None))
    out += [(f"{n}, J={J:5d}, ", 3, (J, n)) for n in ("unrelated to volume", "small cohorts noisier", "large cohorts noisier") for J in JS[1:]]
    out.append(("PART 4 one cohort of volume 0, S263's world, scale estimated; price/gain at h = 1", 0, None))
    out += [(f"{l}, J={J:5d}: ", 4, (J, k)) for l, k in (("gamma in the noisy half", SK*sqrt(5)), ("normal", 0.)) for J in ((100,) if QUICK else (100, 1000, 3000))]
    return out
if __name__ == '__main__':
    pl = plan(); jobs = [(p, i, a) for i, (_, p, a) in enumerate(pl) if p]
    jobs.sort(key=lambda j: -j[2][0])                                      # the longest first
    with Pool(4) as pool: res = dict(zip((j[1] for j in jobs), pool.map(job, jobs, chunksize=1)))
    for i, (head, p, _) in enumerate(pl): print(head + (res[i] if p else ""))
