"""S261, EXPLORATION (no protocol; formulas derived by hand first, this checks them).
Question: a shared term A f, Cov f = G, on top of a model K. Three choices for a target
theta + g'f: leave the term out, estimate it freely (one parameter per column), or predict it
with its covariance. By hand: with P = K^-1 - K^-1 X (X'K^-1X)^-1 X'K^-1, N = A'PA, M = N^-1,
u = A'd0 - g (d0 = weights of the model without the term), the errors above the base e0 are
  left out u'Gu,   free u'Mu,   best min_t t'Mt + (u-t)'G(u-t) = u'(G - G(G+M)^-1 G)u.
Also: working covariance c*G, 1/2 <= c <= 2: never worse than leaving out (needs c<=2) nor than
free (needs c>=1/2). What would count against: any mismatch above 1e-8 or any violation.
Part C: border for the column variance in small one-target tables (illustration). numpy, seed 261.
"""
import numpy as np
r = np.random.default_rng(261)
def blup(K, X, l, x0):
    n, q = X.shape
    return np.linalg.solve(np.block([[K, X], [X.T, np.zeros((q, q))]]), np.r_[l, x0])[:n]
def err(K, l, v, d): return v - 2*d@l + d@K@d
def spd(n, s=1.): B = r.normal(size=(n, n+1)); return s*B@B.T/n
bad = 0; worst = 0; viol = {0.5: [0, 0], 1: [0, 0], 2: [0, 0], 4: [0, 0], .2: [0, 0]}; W = 1000; saved = []
for w in range(W):
    n = r.integers(8, 16); m = r.integers(1, 4); q = r.integers(1, 3)
    X = np.c_[np.ones(n), r.normal(size=(n, q-1))]; A = r.normal(size=(n, m))
    J = spd(n+1) + .2*np.eye(n+1); K, l, v = J[:n, :n], J[:n, n], J[n, n]
    x0 = np.r_[1, r.normal(size=q-1)]; g = r.normal(size=m); G = spd(m, 10**r.uniform(-2, 2))
    Ki = np.linalg.inv(K); P = Ki - Ki@X@np.linalg.solve(X.T@Ki@X, X.T@Ki)
    M = np.linalg.inv(A.T@P@A); d0 = blup(K, X, l, x0); u = A.T@d0 - g; e0 = err(K, l, v, d0)
    KK = K + A@G@A.T; ll = l + A@G@g; vv = v + g@G@g
    E = lambda d: err(KK, ll, vv, d) - e0
    out = E(d0); free = E(blup(K, np.c_[X, A], l, np.r_[x0, g])); best = E(blup(KK, X, ll, x0))
    f = (u@G@u, u@M@u, u@(G - G@np.linalg.solve(G+M, G))@u)
    worst = max(worst, max(abs(a-b)/(1+abs(b)) for a, b in zip((out, free, best), f)))
    bad += best > min(out, free)*(1+1e-9) or best > out*free/(out+free)*(1+1e-7)
    saved.append(best/min(out, free))
    for c in viol:
        e = E(blup(K + c*A@G@A.T, X, l + c*A@G@g, x0))
        viol[c][0] += int(e > out*(1+1e-8)); viol[c][1] += int(e > free*(1+1e-8))
print(f"A. {W} random worlds: largest relative mismatch {worst:.1e}; best above harmonic bound: {bad}")
print("   best/min(out,free): min %.2f median %.2f max %.2f" % tuple(np.quantile(saved, [0, .5, 1])))
print("B. working c*G: worlds worse than [left out, free]:", viol)
print("C. 40 cohorts, 5 columns (years/zones); target one cohort's level; tau2=1; border beta* = u'Mu/u'u")
for name, spread, own in (("complete table, equal volumes", 0, 0), ("complete table, unequal volumes", 1., 0), ("each cohort in one column (rating factor)", 1., 1)):
    J_, T = 40, 5
    cells = [(j, j % T) for j in range(J_)] if own else [(j, t) for j in range(J_) for t in range(T)]
    n = len(cells); vol = np.exp(spread*r.normal(size=n)); s2 = 5.
    Z = np.array([[float(c[0] == j) for j in range(J_)] for c in cells]); A = np.array([[float(c[1] == t) for t in range(T)] for c in cells])
    K = Z@Z.T + np.diag(s2/vol); X = np.ones((n, 1)); l = Z[:, 0]; g = A[0] if own else np.ones(T)/T
    d0 = blup(K, X, l, np.ones(1)); u = A.T@d0 - g; e0 = err(K, l, 1., d0)
    B = A - A[:, [0]]; B = B[:, 1:]                       # contrasts: free model with the mean kept
    free = err(K, l, 1., blup(K, np.c_[X, B], l, np.r_[1, (g[1:])])) - e0
    s = u@u
    print(f"   {name}: e0 {e0:.3f}, u'u {s:.2e}, free costs {free:.2e} ({100*free/e0:.1f} %), border beta*/tau2 {free/s if s>1e-20 else float('nan'):.3f}")
