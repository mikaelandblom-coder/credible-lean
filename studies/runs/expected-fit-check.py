"""EXPLORATION, no protocol: numbers behind Finding 194 (Buehlmann-Straub at the expected tau-hat^2, any number of cohorts).
Written after the results were seen; it repeats the checks, it does not test anything on fresh ground.
Rule: the best predictor of the model without correlation, with the constant max(tau^2 - cbar, 0) for tau^2.
  A  equal correlations: largest ratio to the best rule found by search (Nelder-Mead over volumes and tau^2), against Finding 20 and A/a
  B  exact fractions: with cbar < 0 the bound A/a fails
  C  the ratio grows with J at fixed r (target volume 1, m others of volume 1/m, tau^2 = cbar)
  D  the constant against the random tau-hat^2 (normal data, noise variance known, cut at 0), paired, 100 000 draws
Run: python3 studies/runs/expected-fit-check.py   (needs numpy, scipy; about a minute)
"""
from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize


def solve(M, b, g):
    """min y'My - 2b'y with g'y = 1; y_i = d_i sqrt(v_i), g_i = sqrt(w_i): well scaled for very unequal volumes."""
    x, z = np.linalg.solve(M, b), np.linalg.solve(M, g)
    return x + (1 - g @ x) / (g @ z) * z


def equi(J, r):
    return (1 - r) * np.eye(J) + r * np.ones((J, J))


def cbar(g, R):
    off = ~np.eye(len(g), dtype=bool)
    return (np.outer(g, g) * R)[off].sum() / np.outer(g * g, g * g)[off].sum()


def ratio(g, R, tau2, j=0):
    w, I = g * g, np.eye(len(g))
    t = max(tau2 - cbar(g, R), 0)
    y, ys = solve(t * np.diag(w) + I, t * g[j] * I[j], g), solve(tau2 * np.diag(w) + R, tau2 * g[j] * I[j], g)
    mse = lambda y: tau2 * ((y * g - I[j]) ** 2).sum() + y @ R @ y
    return mse(y) / mse(ys)


def part_a(rng):
    print('A  J    r   largest found  Finding 20    A/a')
    for J in (2, 3, 4, 6):
        for r in (.2, .5, .8):
            R, best = equi(J, r), 0
            def f(x):
                g = np.exp(np.clip(x[:J], -16, 16)); g /= g.max()
                return -ratio(g, R, cbar(g, R) * np.exp(np.clip(x[J], -12, 12)))
            for s in range(12):
                x0 = np.r_[rng.normal(0, 2, J) - (rng.random(J) < .4) * 6, rng.normal(0, 1.5)]
                best = max(best, -minimize(f, x0, method='Nelder-Mead', options=dict(maxiter=4000, maxfev=4000)).fun)
            a, A = 1 - r, 1 + (J - 1) * r
            print(f'  {J:2d}  {r:.1f} {best:13.4f} {(A + a) ** 2 / (4 * a * A):12.4f} {A / a:8.3f}')


def inv_apply(M, b):
    n = len(b); M = [list(map(F, M[i])) + [F(b[i])] for i in range(n)]
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c] != 0); M[c], M[p] = M[p], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for i in range(n):
            if i != c: M[i] = [x - M[i][c] * y for x, y in zip(M[i], M[c])]
    return [M[i][n] for i in range(n)]


def part_b():
    g, s, rho, tau2 = [1, 100, 1, 1], [1, -1, 1, 1], F(9, 10), F(1, 10 ** 7)   # volumes g^2
    n = len(g)
    V = [[(F(1) if i == k else rho * s[i] * s[k]) / (g[i] * g[k]) for k in range(n)] for i in range(n)]
    pairs = [(i, k) for i in range(n) for k in range(n) if i != k]
    cb = sum(g[i] ** 2 * g[k] ** 2 * V[i][k] for i, k in pairs) / sum(F(g[i] ** 2 * g[k] ** 2) for i, k in pairs)
    t = max(tau2 - cb, F(0))
    def blup(K, t):
        x, o = inv_apply(K, [t] + [0] * (n - 1)), inv_apply(K, [1] * n)
        return [a + (1 - sum(x)) / sum(o) * b for a, b in zip(x, o)]
    mse = lambda d: tau2 * sum((d[i] - (i == 0)) ** 2 for i in range(n)) + sum(d[i] * V[i][k] * d[k] for i in range(n) for k in range(n))
    d = blup([[(t + V[i][i]) if i == k else 0 for k in range(n)] for i in range(n)], t)
    e = blup([[V[i][k] + (tau2 if i == k else 0) for k in range(n)] for i in range(n)], tau2)
    A, a = 1 + 3 * rho, 1 - rho
    print(f'B  volumes {[x * x for x in g]}, correlations +-{rho} (signs {s}), tau2 {float(tau2)}: cbar {float(cb):.5f}, ratio {float(mse(d) / mse(e)):.3f}, A/a {float(A / a):.3f}')


def part_c():
    print('C  r    m   ratio   1/2 + r(m-1)/3   A/a')
    for r in (.1, .5, .8):
        for m in (2, 10, 100, 500):
            g = np.r_[1, np.full(m, m ** -.5)]; R = equi(m + 1, r)
            print(f'  {r:.1f} {m:4d} {ratio(g, R, cbar(g, R)):8.3f} {.5 + r * (m - 1) / 3:10.3f} {(1 + m * r) / (1 - r):12.3f}')


def part_d(rng, n=100000):
    print('D  r   J  tau2   random  constant  difference (se), as multiples of the best rule\'s error')
    for r, m in ((0., 1), (.5, 1), (.5, 2), (.5, 10)):
        J = m + 1; g = np.r_[1, np.full(m, m ** -.5)]; w = g * g; W = w.sum(); R = equi(J, r); C = R / np.outer(g, g)
        tau2 = cbar(g, R) if r > 0 else 1.
        mu = np.sqrt(tau2) * rng.normal(size=(n, J)); X = mu + rng.normal(size=(n, J)) @ np.linalg.cholesky(C).T
        def rule(t):
            k = 1 / (t[:, None] + 1 / w); z = t * k[:, 0]
            return z * X[:, 0] + (1 - z) * (X * k).sum(1) / k.sum(1)
        that = np.maximum((((X - (X @ w / W)[:, None]) ** 2) @ w - (J - 1)) / (W - (w * w).sum() / W), 0)
        ys = solve(tau2 * np.diag(w) + R, tau2 * np.eye(J)[0] * g[0], g) * g
        best = tau2 * ((ys - np.eye(J)[0]) ** 2).sum() + ys @ C @ ys
        a = (rule(that) - mu[:, 0]) ** 2 / best; b = (rule(np.full(n, max(tau2 - cbar(g, R), 0))) - mu[:, 0]) ** 2 / best
        print(f'  {r:.1f} {J:3d} {tau2:6.3f} {a.mean():7.3f} {b.mean():8.3f} {(a - b).mean():9.3f} ({(a - b).std() / n ** .5:.3f})')


if __name__ == '__main__':
    rng = np.random.default_rng(194)
    part_a(rng); part_b(); part_c(); part_d(rng)
