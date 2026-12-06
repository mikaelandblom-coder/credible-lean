"""S122 (Finding 73): split vs Buhlmann-Straub on the totals under mixed Poisson counts.

One cohort, exposure W, rate phi ~ G (mean 1), N | phi ~ Poisson(W phi); severity level psi with
mean 1, CV cvY; per-claim sd r (k = r^2/cvY^2). Known collectives. Exact sums over N (mpmath):
  MSE(split) = mu2 tF2 (1 - zF) + tY2 E[k/(N+k) (2 phi phiH(N) - phiH(N)^2)]   (Finding 71)
  MSE(totals) = tP2 s/(tP2 + s)
plus the bounds of Finding 73: excess <= tY2 E[zY (phiH - E[phi|N])^2] (Lean) and the ratio cap
1 + cvY^2/(1 + cvY^2) * E(phiH - E[phi|N])^2 / E Var(phi | N) (derived).
Run: python3 studies/runs/freqsev-mixed-poisson.py  (needs mpmath, numpy)
"""
from mpmath import mp, mpf, exp, log
import numpy as np
mp.dps = 25

def world(atoms, W, cvY, r, NMAX=500):
    lb = sum(p*f for p, f in atoms); tF2 = sum(p*f*f for p, f in atoms) - lb**2
    tY2 = cvY**2; s2 = r**2; mu2 = 1 + tY2; k = s2/tY2
    zF = W*tF2/(W*tF2 + lb); ph = lambda n: lb + zF*(n/W - lb)
    pmf = []
    for p, f in atoms:
        L = W*f; pn = exp(-L); row = []
        for n in range(NMAX):
            if n > 0: pn *= L/n
            row.append(pn)
        pmf.append(row)
    E = B = mseD = mseB = 0
    for n in range(NMAX):
        pN = sum(p*pmf[i][n] for i, (p, f) in enumerate(atoms))
        if pN == 0: continue
        Ef = sum(p*f*pmf[i][n] for i, (p, f) in enumerate(atoms))/pN
        Ef2 = sum(p*f*f*pmf[i][n] for i, (p, f) in enumerate(atoms))/pN
        zY = n/(n + k)
        E += pN*(1 - zY)*(2*Ef*ph(n) - ph(n)**2)
        B += pN*zY*(ph(n) - Ef)**2
        mseD += pN*(ph(n) - Ef)**2; mseB += pN*(Ef2 - Ef**2)
    prod = mu2*tF2*(1 - zF) + tY2*E
    tP2 = (tF2 + lb**2)*mu2 - lb**2; s = lb*(s2 + mu2)/W; tot = tP2*s/(tP2 + s)
    return dict(ratio=prod/tot, excess=prod - tot, bound=tY2*B,
                cap=1 + tY2/mu2*mseD/mseB, fexcess=mseD/mseB)

def twopoint(p, mult):
    p = mpf(p); f2 = mpf(mult); return [(1 - p, (1 - p*f2)/(1 - p)), (p, f2)]

def lognormal(cv, K):
    s2 = float(log(1 + cv**2)); x, w = np.polynomial.hermite_e.hermegauss(K); w = w/w.sum()
    return [(mpf(wi), mpf(np.exp(-s2/2 + s2**.5*xi))) for xi, wi in zip(x, w)]

def show(label, d):
    print(f"{label}: ratio {float(d['ratio']):.4f}  excess {float(d['excess']):.4f}  "
          f"bound {float(d['bound']):.4f}  freq excess over Bayes {float(d['fexcess']):.4f}  "
          f"cap {float(d['cap']):.4f}")

print("Two-point prior (5% at 5.4x the mean), W 1, sigma/m 0.3 (Finding 72):")
for cvY in (1, 4):
    show(f"  CV(psi) {cvY}", world(twopoint('0.05', '5.4'), mpf(1), mpf(cvY), mpf('0.3')))
print("Poisson-lognormal, worst ratio over W in {0.2,0.5,1,2,5,20}:")
for cv, K in ((0.5, 80), (1.0, 100), (1.25, 120), (1.5, 120), (2.0, 140)):
    for region, cvYs, rs in (("realistic CV(psi)<=1, sigma/m>=1", (0.1, 0.3, 0.5, 1), (1, 2, 3)),
                             ("corner CV(psi) 1-4, sigma/m 0.1-0.3", (1, 2, 4), (0.1, 0.3))):
        best = None
        for W in (0.2, 0.5, 1, 2, 5, 20):
            for cvY in cvYs:
                for r in rs:
                    d = world(lognormal(cv, K), mpf(W), mpf(cvY), mpf(r))
                    if best is None or d['ratio'] > best[0]['ratio']: best = (d, W, cvY, r)
        d, W, cvY, r = best
        show(f"  CV(phi) {cv}, {region} (W {W}, CV(psi) {cvY}, sigma/m {r})", d)
