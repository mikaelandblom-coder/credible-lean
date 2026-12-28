"""S262, EXPLORATION with the expectation written first (2026-12-28; article 2, open question 1).
Question: independent cohorts, known noise variances, skewed claims, many cohorts. Does the comparison
"always fit" against "test first" (article 2, Theorem 5.1) hold for the ACTUAL squared errors, cross term
included, as for normal data?
By hand, before the run: yes in the limit, cohort by cohort, if excess kurtoses are bounded and no cohort
dominates. Price / (s^2 v^2) -> rho_c(h). First correction for equal volumes, noise kurtosis g:
2 h E[a(Z)Z] g / sqrt(J (2+g)), a(Z) the fitted h-hat; E = Phi(h) for always fitting,
Phi(h-c) + c phi(c-h) for a cut-off c. It is not small at J = 100.
Against: ratios that stay away from rho_c(h) as J grows, or a robust test that beats always fitting for
h > c/2 at the largest J.
World: mean of a cohort = level + noise; noise gamma, skewness 2.8 (excess kurtosis 11.76), variance 1/w;
levels gamma with the same skewness, variance t2; volumes equal or 1:10 (log-even). h = t2/s, s the true sd.
Rules: fit (cut at 0); switch at 1.645 with (T) the true s, (R) the root of the summed squared
contributions, (N) the normal formula. Reported: summed price over s^2 sum v^2 (se). numpy, seed 262.
Part 2 (added after a first look at part 1): volumes 1:1000, errors weighted by volume, as in the theorem of
notes/switch-skewed.md. Part 1 is unweighted.
"""
import numpy as np
from math import erf, exp, pi, sqrt
r = np.random.default_rng(262); SK = 2.8; A = 4/SK**2; G = 6/A; C = 1.645
Phi = lambda x: .5*(1+erf(x/sqrt(2))); phi = lambda x: exp(-x*x/2)/sqrt(2*pi)
rho = lambda h: h*h*Phi(-h)+Phi(h)-h*phi(h)
def rhoc(h):  # E(H 1{H>C} - h)^2, H = h+Z
    d = C-h; return h*h*Phi(d) + Phi(-d) + d*phi(d)
def draw(shape): return (r.standard_gamma(A, shape)-A)/sqrt(A)
def run(J, h, spread, R, vw=False):
    w = np.exp(np.linspace(0, np.log(spread), J)); u = w if vw else np.ones(J); W = w.sum(); S2 = (w*w).sum()
    q = w*w/S2                                     # weights of the estimate (centering corrected below)
    t = 0.
    for _ in range(200):                           # true sd, large-J form with both kurtoses
        k = t + 1/w; s = sqrt((q*q*(2*k*k + G/w**2 + G*t*t)).sum()); t = h*s
    trP2 = (q*0).sum() + S2*(1 - 2*(w**3).sum()/(S2*W) + S2/W**2)
    res = []; hh = []
    B = max(1, int(2e6//J)); done = 0
    while done < R:
        n = min(B, R-done); done += n
        L = sqrt(t)*draw((n, J)); y = L + draw((n, J))/np.sqrt(w)
        m = (y@w)/W; d = y - m[:, None]            # P y = w d
        # y'P^2y = |w d - w sum(w^2 d)/... |: P = diag(w) - ww'/W, P y = w d, y'P'Py = sum (w d)^2
        t2 = ((w*d)**2).sum(1)/trP2 - (W - S2/W)/trP2
        c = q*(d*d - 1/w); sR = np.sqrt(((c - q*np.maximum(t2, 0)[:, None])**2).sum(1))
        kh = np.maximum(t2, 0)[:, None] + 1/w; sN = np.sqrt((2*(q*kh)**2).sum(1))
        def pred(tt):
            tt = tt[:, None]; g = w/(1 + tt*w); mm = (y*g).sum(1)/g.sum(1)
            z = tt*w/(1+tt*w); return mm[:, None] + z*(y - mm[:, None])
        best = pred(np.full(n, t)); f = np.maximum(t2, 0); D0 = pred(np.zeros(n))
        out = []
        for a in (f, f*(t2 > C*s), f*(t2 > C*sR), f*(t2 > C*sN)):
            x = pred(a) - best; out.append((x*x + 2*x*(best - L))@u)
        x = D0 - best; out.append((x*x + 2*x*(best - L))@u)
        res.append(np.array(out).T); hh.append((t2-t)/s)
    res = np.concatenate(res); hh = np.concatenate(hh)
    k = t + 1/w; unit = s*s*(u*w*w*k).sum()          # X = Sigma P^2 y ~ w d
    return res.mean(0)/unit, res.std(0)/sqrt(len(res))/unit, hh.std(), (res[:, 2]-res[:, 0]).mean()/unit, (res[:, 2]-res[:, 0]).std()/sqrt(len(res))/unit, sR
print("limit: rho(h) for fit, rho_c(h) for switch, h^2 for average; price in units s^2 v^2")
for spread in (1, 10):
    for h in (.25, .5, 1., 1.5):
        a1 = 2*h*G/sqrt(2+G)
        print(f"volumes 1:{spread} h={h}: LIMIT fit {rho(h):.2f} switch {rhoc(h):.2f} avg {h*h:.2f} | order J^-1/2 cross term at J=100: fit +{a1*Phi(h)/10:.2f} switch +{a1*(Phi(h-C)+C*phi(C-h))/10:.2f}")
        for J, R in ((100, 12000), (1000, 4000), (10000, 800)):
            p, e, sd, dm, de, _ = run(J, h, spread, R)
            print(f"   J={J:5d} fit {p[0]:.2f} ({e[0]:.2f}) sw-true {p[1]:.2f} ({e[1]:.2f}) sw-robust {p[2]:.2f} ({e[2]:.2f}) sw-normal {p[3]:.2f} ({e[3]:.2f}) avg {p[4]:.2f} | sd check {sd:.2f} | robust-fit {dm:+.2f} ({de:.2f})", flush=True)
print("PART 2: volumes 1:1000, volume-weighted errors")
for h in (.25, 1., 1.5):
    print(f" h={h}: LIMIT fit {rho(h):.2f} switch {rhoc(h):.2f} avg {h*h:.2f}")
    for J, R in ((1000, 4000), (10000, 800)):
        p, e, sd, dm, de, _ = run(J, h, 1000, R, True)
        print(f"   J={J:5d} fit {p[0]:.2f} ({e[0]:.2f}) sw-true {p[1]:.2f} ({e[1]:.2f}) sw-robust {p[2]:.2f} ({e[2]:.2f}) avg {p[4]:.2f} ({e[4]:.2f}) | robust-fit {dm:+.2f} ({de:.2f})", flush=True)
