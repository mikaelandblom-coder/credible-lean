"""S211: which part of Finding 133 does each model get? (notes/goal-safety.md, S2). Random matrices and closed forms, no simulated
claims. The rule is the BLUP on working levels and noise. 'worst' = largest eigenvalue (every cohort, every total) or entry of
MSE(rule) - MSE(benchmark), relative; <= 0 up to rounding means never worse.
Run: python3 studies/runs/safe-models.py > studies/runs/safe-models.out.txt   (about 20 seconds)"""
import numpy as np
rng = np.random.default_rng(211)
N = 6000
f2 = lambda *s: np.exp(rng.uniform(-np.log(2), np.log(2), *s))
up = lambda *s: np.exp(rng.uniform(-np.log(2), 3, *s))            # at least half the right one, else anything
O = lambda n: np.ones((n, n))
def pd(n):
    A = rng.normal(size=(n, n)) * np.exp(rng.normal(size=(1, n)))
    return A @ A.T + .05 * np.eye(n)
def mse(C, L, V):
    D = C - np.eye(len(L))
    return D @ L @ D.T + C @ V @ C.T
def gls(K):
    g = np.linalg.solve(K, np.ones(len(K))); return np.outer(np.ones(len(K)), g / g.sum())
def rule(Lh, Vh, known=False):
    K = Lh + Vh; B = Lh @ np.linalg.inv(K)
    return B if known else B + (np.eye(len(K)) - B) @ gls(K)
top = lambda M, s: np.linalg.eigvalsh((M + M.T) / 2).max() / np.abs(s).max()
worst = {}
def see(k, x): worst[k] = max(worst.get(k, -9.), x)

for _ in range(N):
    n = rng.integers(2, 6); L, V = pd(n), pd(n); r = f2()
    see("1 k within two | volume-weighted average, average fitted by the rule", top(mse(rule(L, r * V), L, V) - mse(gls(V), L, V), L + V))
    see("1 k within two | average with the working weights", np.diag(mse(rule(L, r * V), L, V) - mse(gls(L + r * V), L, V)).max() / np.abs(L + V).max())
    W = pd(n); W *= np.linalg.eigvals(np.linalg.solve(W, V)).real.max() / 2 * np.exp(rng.exponential())
    see("2 noise any shape, V <= 2 Vh | known tariff", top(mse(rule(L, W, True), L, V) - L, L + V))
    see("2 noise any shape, V <= 2 Vh | own experience", top(mse(rule(L, W, True), L, V) - V, L + V))
    W = pd(n); W *= np.linalg.eigvals(np.linalg.solve(W, L)).real.max() / 2 * np.exp(rng.exponential())
    see("3 levels any shape, L <= 2 Lh | own experience", top(mse(rule(W, V), L, V) - V, L + V))
    see("3 levels any shape, L <= 2 Lh | known tariff", top(mse(rule(W, V, True), L, V) - L, L + V))
    g = rng.integers(0, 2, n); G = (g[:, None] == g) * 1.; a, b = np.exp(rng.normal(0, 2, 2)); D = np.diag(np.exp(rng.normal(0, 2, n)))
    L = a * np.eye(n) + b * G; l = up(2)
    see("4 groups, each variance >= half | own experience", top(mse(rule(l[0] * a * np.eye(n) + l[1] * b * G, D), L, D) - D, L + D))
    l = f2(2); Lh = l[0] * a * np.eye(n) + l[1] * b * G
    see("4 groups, each variance within two | known tariff", top(mse(rule(Lh, D, True), L, D) - L, L + D))
    A, B = rng.integers(2, 4, 2); Q = [np.eye(A * B), np.kron(np.eye(A), O(B)), np.kron(O(A), np.eye(B))]
    t = np.exp(rng.normal(0, 2, 3)); L = sum(x * y for x, y in zip(t, Q)); Lh = sum(x * y for x, y in zip(t * f2(3), Q)); I = np.eye(A * B)
    see("5 crossed, balanced, each variance within two | known tariff", top(mse(rule(Lh, I, True), L, I) - L, L + I))
    see("5 crossed, balanced, each variance within two | average", top(mse(rule(Lh, I), L, I) - mse(gls(I), L, I), L + I))
    T = rng.integers(2, 6); M = np.minimum.outer(np.arange(T), np.arange(T)) * 1.; p, q = np.exp(rng.normal(0, 2, 2)); D = np.diag(np.exp(rng.normal(0, 1, T)))
    L = p * O(T) + q * M; e = np.eye(T)[-1]; l = up(2)
    see("6 random walk, start and drift each >= half | last year", e @ (mse(rule(l[0] * p * O(T) + l[1] * q * M, D, True), L, D) - D) @ e / (L + D).max())
    see("6 random walk, k within two, unknown mean | volume-weighted mean of the years", e @ (mse(rule(L, f2() * D), L, D) - mse(gls(D), L, D)) @ e / (L + D).max())
    see("6 random walk, drift ten times the right one | volume-weighted mean of the years", e @ (mse(rule(p * O(T) + 10 * q * M, D), L, D) - mse(gls(D), L, D)) @ e / (L + D).max())
print(f"rule | benchmark: worst relative excess ({N} random cases)")
for k in sorted(worst): print(f"  {k:84s} {worst[k]: .1e}  {'never worse' if worst[k] < 1e-8 else 'CAN BE WORSE'}")

print("a cohort without data, one neighbour in its group (tau2 = 1, noise .5), group share phi used as ph:")
for phi, ph in ((.2, .2), (.2, .4), (.2, .5)):
    c = ph / 1.5; print(f"  phi={phi} used={ph}: MSE(rule) - MSE(tariff) = {c * c * 1.5 - 2 * c * phi: .3f}")
print("a common shock c ignored (tau2 = 1, noise 1, J cohorts), excess over the tariff: one cohort, the total")
for J, c in ((2, 1), (5, 1), (2, 3)):
    E = mse(np.eye(J) / 2, np.eye(J), c * O(J) + np.eye(J)) - np.eye(J)
    print(f"  J={J} c={c}: {E[0, 0]: .2f}  {E.sum(): .2f}")
print("layers split (tau2 = 1, noise 1 each, level correlation -1, true k): MSE of the total, split", 2 * .25, " tariff", 0.)
print("Bornhuetter-Ferguson, R = p U + e, p = 1/2, Var U = 1, Var e = s: CL weight with k halved, best CL weight, MSE(blend) - MSE(BF)")
p = .5
for s in (.05, .2, .25, .4):
    z = lambda s: p * (p * (1 - p) - s) / ((1 - p) * (p * p + s)); gap = (p * p + s) * (1 - p) ** 2 / p ** 2; zh = z(s / 2)
    print(f"  s={s}: {zh: .2f} {z(s): .2f} {gap * ((zh - z(s)) ** 2 - z(s) ** 2): .3f}")
