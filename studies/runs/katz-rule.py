# S209. Katz's (1961) smooth rule against the truncated fit, in the limit problem of Finding 129.
# One observation X = h + Z, Z standard normal, h >= 0 unknown (h = tau^2 in standard errors of its estimate).
# Truncated fit: max(X,0). Katz: X + phi(X)/Phi(X), the mean of h given X under a flat prior on h >= 0.
# Average: 0, price h^2. Prices are E(rule - h)^2. Run (seconds): python3 studies/runs/katz-rule.py
import numpy as np
from math import erfc, exp, pi, sqrt
t = np.linspace(-14, 14, 280001); w = np.exp(-t*t/2)/sqrt(2*pi)*(t[1]-t[0])
G = np.linspace(-14, 32, 46001)
V = np.array([exp(-a*a/2)/sqrt(2*pi)/(.5*erfc(-a/sqrt(2))) for a in G])
nu = lambda x: np.interp(x, G, V)
E = lambda f: float(np.sum(f*w))
trunc = lambda h: E((np.maximum(t+h, 0)-h)**2)
katz = lambda h: E((t+nu(t+h))**2)
katz_formula = lambda h: 1-h*E(nu(t+h))                                    # his p. 139
trunc_formula = lambda h: 1-E(np.where(t+h < 0, (t+h)**2-2*(t+h)*h, 0))    # his p. 139
def root(f, a, b):
    s = f(a) > 0
    for _ in range(45):
        m = (a+b)/2; a, b = (m, b) if (f(m) > 0) == s else (a, m)
    return a
print("    h  average  truncated    Katz")
for h in [0, .25, .5, .84, 1, 1.5, 2, 3, 4]:
    print(f"{h:5.2f} {h*h:8.4f} {trunc(h):10.4f} {katz(h):7.4f}")
hs = np.linspace(0, 6, 121); T = np.array([trunc(h) for h in hs]); K = np.array([katz(h) for h in hs])
gap = max(max(abs(trunc(h)-trunc_formula(h)), abs(katz(h)-katz_formula(h))) for h in hs)
print(f"largest gap to Katz's two formulas: {gap:.1e}")
print(f"beats the average for h above: truncated {root(lambda h: trunc(h)-h*h,.1,2):.4f}, Katz {root(lambda h: katz(h)-h*h,.1,2):.4f}")
print(f"Katz below truncated for h above {root(lambda h: trunc(h)-katz(h),.1,1.5):.4f}; sign changes on the grid 0..6: {int(np.sum((T-K)[1:]*(T-K)[:-1]<0))}")
print(f"largest saving {max(T-K):.3f} at h = {hs[np.argmax(T-K)]:.2f}; largest price on the grid: truncated {max(T):.3f}, Katz {max(K):.3f}; lowest Katz {min(K):.3f} at h = {hs[np.argmin(K)]:.2f}")
