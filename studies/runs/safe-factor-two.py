"""S210: k = noise variance / level variance wrong by at most a factor two: is the credibility rate ever worse than the
tariff / average, or than own experience? (notes/goal-safety.md). Random matrices and closed forms, no simulated claims.
Levels L, noise V any covariance matrices; the rule is the BLUP on L and r V. 'worst' = largest eigenvalue (matrix order: every
cohort, every total) or largest entry of MSE(rule) - MSE(benchmark), relative; <= 0 up to rounding means never worse.
Run: python3 studies/runs/safe-factor-two.py > studies/runs/safe-factor-two.out.txt"""
import numpy as np
rng = np.random.default_rng(210)
N = 20000
def pd(n):
    A = rng.normal(size=(n, n)) * np.exp(rng.normal(size=(1, n)))
    return A @ A.T + .05 * np.eye(n)
def mse(C, L, V):
    D = C - np.eye(len(L))
    return D @ L @ D.T + C @ V @ C.T
def rules(L, Vh):
    Ki = np.linalg.inv(L + Vh); o = np.ones(len(L)); g = Ki @ o / (o @ Ki @ o)
    A = np.outer(o, g)
    return L @ Ki, A + L @ (Ki - np.outer(Ki @ o, g)), A          # known mean, estimated mean, fitted average
top = lambda M, s: np.linalg.eigvalsh((M + M.T) / 2).max() / s
f2 = lambda: np.exp(rng.uniform(-np.log(2), np.log(2)))

w = dict.fromkeys(["tariff", "own", "own, estimated average", "average, summed", "average, one cohort"], -9.)
for i in range(N):
    n = rng.integers(2, 6); shared = i % 2
    L = np.exp(2 * rng.normal()) * np.eye(n) if shared else pd(n)
    V = pd(n); B, H, A = rules(L, f2() * V)
    s = np.abs(mse(B, L, V)).max(); w["tariff"] = max(w["tariff"], top(mse(B, L, V) - L, s))
    w["own"] = max(w["own"], top(mse(B, L, V) - V, s))
    s = np.abs(mse(H, L, V)).max(); w["own, estimated average"] = max(w["own, estimated average"], top(mse(H, L, V) - V, s))
    if shared:
        E = mse(H, L, V) - mse(A, L, V)
        w["average, summed"] = max(w["average, summed"], np.trace(E) / s)
        w["average, one cohort"] = max(w["average, one cohort"], np.diag(E).max() / s)
print(f"k wrong by at most a factor two, any L and V ({N} random cases)")
for a, b in w.items(): print(f"  against {a:24s} worst {b: .1e}   {'never worse' if b < 1e-8 else 'CAN BE WORSE'}")

print("two is sharp, one cohort, known tariff (level variance t, noise v, k used = r k):")
for r, t, v in ((.5, 1e-3, 1), (.45, 1e-3, 1), (2, 1, 1e-3), (2.2, 1, 1e-3)):
    z = t / (t + r * v); m = (1 - z) ** 2 * t + z * z * v
    print(f"  r={r:<5} t={t:<6} v={v:<6} worse than tariff: {m > t + 1e-15}   worse than own: {m > v + 1e-15}")

best = (0,)
for _ in range(N):
    v = np.exp(rng.normal(size=3) * 1.5); r = f2(); _, H, A = rules(np.eye(3), r * np.diag(v))
    d = np.diag(mse(H, np.eye(3), np.diag(v)) - mse(A, np.eye(3), np.diag(v)))
    if d.max() > best[0]: best = (d.max(), r, v, d)
print("counterexample, one cohort against the fitted average, independent cohorts, t=1:")
if len(best) > 1: print(f"  r={best[1]:.2f} v={best[2].round(2)} MSE(rule)-MSE(average) by cohort {best[3].round(3)}, sum {best[3].sum():.3f}")
else: print("  none found")

w = -9.
for _ in range(N):
    n = rng.integers(2, 6); S = pd(n); b = rng.normal(size=n); s2 = np.exp(rng.normal()); k = 2 * s2 / (b @ b) * rng.uniform()
    A = np.linalg.solve(S + k * np.eye(n), S); V = s2 * np.linalg.inv(S)
    w = max(w, top(mse(A, np.outer(b, b), V) - V, np.abs(V).max()))
print(f"ridge regression, penalty < 2 s2/|b|^2, against least squares (L = b b'): worst {w:.1e}")
