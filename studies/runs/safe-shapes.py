"""S213: one cohort against the average with the working weights; several level variances misjudged separately, against the tariff
(notes/goal-safety.md, S4; Findings 136, 137). Random matrices and closed forms, no simulated claims. Excess = MSE(rule) - MSE(reference),
relative; 'worst' <= 0 up to rounding means never worse in this search.
Run: python3 studies/runs/safe-shapes.py > studies/runs/safe-shapes.out.txt   (about 15 seconds)"""
import numpy as np
rng = np.random.default_rng(213); N = 15000
O = lambda n: np.ones((n, n))
def pd(n):
    A = rng.normal(size=(n, n)) * np.exp(rng.normal(size=(1, n))); return A @ A.T + .02 * np.eye(n)
gls = lambda K: (lambda x: x / x.sum())(np.linalg.solve(K, np.ones(len(K))))
def excess(L, V, Lh, Vh, w, ref=None):
    """ref None: known tariff; else weights of an average, and the rule estimates its own average"""
    K = Lh + Vh; d = np.linalg.solve(K, Lh @ w); a = 0 * d
    if ref is not None: d = d + gls(K) * (w.sum() - d.sum()); a = ref * w.sum()
    f = lambda d: (d - w) @ L @ (d - w) + d @ V @ d
    return (f(d) - f(a)) / (w @ (L + V) @ w)
W = {}
def see(k, x): W[k] = max(W.get(k, -9.), x)
miss = 0
for _ in range(N):
    n = rng.integers(2, 6); I = np.eye(n); e = I[0]; t = np.exp(rng.normal(0, 1.5)); v = np.exp(rng.normal(0, 2, n)); D = np.diag(v); r = np.exp(rng.uniform(-1.5, 1))
    x = excess(t * I, D, t * I, r * D, e, gls(t * I + r * D)); p = 1 / (t + r * v[1:]); p /= p.sum(); H = p @ p; rho = p * p @ (t + v[1:])
    crit = v[0] * (1 - 2 * r + 2 * (1 - r) * H) - t - rho; miss += (crit > 0) != (x > 0) and abs(x) > 1e-12
    if r >= .75: see("1 one cohort, independent, k^/k >= 3/4 | average with the working weights", x)
    V = pd(n)
    for lo, hi in ((.75, 1), (1, 2)):
        r = rng.uniform(lo, hi)
        ok = gls(t * I + r * V).min() >= 0
        see(f"2 one cohort, correlated noise, k^/k in [{lo}, {hi}], average's weights {'all >= 0' if ok else 'some < 0'} | that average", excess(t * I, V, t * I, r * V, e, gls(t * I + r * V)))
    g = rng.integers(0, 2, n); G = (g[:, None] == g) * 1.; a, b = np.exp(rng.normal(0, 1.5, 2)); s = 1. + rng.integers(0, 2, 2)
    L = s[0] * a * I + s[1] * b * G; Lh = a * I + b * G; w = np.exp(rng.normal(0, 2, n))
    for nm, y in (("one cohort", e), ("total, weights >= 0", w), ("any combination", rng.normal(size=n))):
        see(f"3 groups, true/working in {{1, 2}} each | {nm}, tariff", excess(L, 2 * D, Lh, D, y))
        see(f"4 groups, the same, average estimated | {nm}, volume-weighted average", excess(L, 2 * D, Lh, D, y, gls(D)))
        see(f"4 groups, the same, average estimated | {nm}, true GLS average", excess(L, 2 * D, Lh, D, y, gls(L + 2 * D)))
    A, B = rng.integers(2, 4, 2); m = A * B; Q = [np.eye(m), np.kron(np.eye(A), O(B)), np.kron(O(A), np.eye(B))]
    c = np.exp(rng.normal(0, 1.5, 3)); s = 1. + rng.integers(0, 2, 3); D = np.diag(np.exp(rng.normal(0, 2, m)))
    L = sum(x * y * q for x, y, q in zip(c, s, Q)); Lh = sum(x * q for x, q in zip(c, Q))
    see("5 crossed, true/working in {1, 2} each | one cell, tariff", excess(L, 2 * D, Lh, D, Q[0][0]))
    see("5 crossed, the same | total, weights >= 0, tariff", excess(L, 2 * D, Lh, D, np.exp(rng.normal(0, 2, m))))
print(f"the condition of Finding 136 (b) disagrees with the sign of the excess in {miss} of {N} cases")
print("rule | target, reference: worst relative excess")
for k in sorted(W): print(f"  {k:100s} {W[k]: .1e}  {'never worse here' if W[k] < 1e-9 else 'CAN BE WORSE'}")
print("one group, one large cohort (noise 1), m small ones; working variances own 1, shared 1; true 2 and 1/2. Summed excess over the tariff:")
for m in (20, 40, 60, 100, 400):
    print(f"  m={m:3d}", *(f" noise {vb}: {tot: .2f}" for vb in (99, 999, 9999) for n, D in ((m + 1, np.diag(np.r_[1., np.full(m, vb)])),)
        for C in (np.linalg.solve(np.eye(n) + O(n) + D, np.eye(n) + O(n)).T,) for L in (2 * np.eye(n) + .5 * O(n),)
        for tot in (np.trace((C - np.eye(n)) @ L @ (C - np.eye(n)).T + C @ D @ C.T - L),)))
