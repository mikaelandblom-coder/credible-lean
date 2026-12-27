# Figure 1 of article 3 (paper/journal/a3/article.tex): what dropping the youngest year, or entering it as mature, costs.
# Exact calculation, no simulation, no data. One cohort level mu_j ~ (mu, tau^2), mu known (the limit of many cohorts),
# three accident years with developed shares (1, 1, p). Chain-ladder ultimate U_k = mu_j + noise_k, noises uncorrelated,
# Var = c + (nu/w)/p_k: cell noise nu/(w p), plus a year part c. tau^2 = 1, nu/w = 1; c = 0 (left panel) and c = 0.5
# (right panel; the year-effect variance of the article's worked example). Target: mu_j. A rule is weights a (sum 1) and a
# factor z: predictor mu + z (a.U - mu), error (1-z)^2 tau^2 + z^2 sum a_k^2 Var_k. Cost = % above the best rule.
#   drop       the young year is left out; weights and factor best for the other two
#   mature     the young year is taken to have the noise of a mature one, in the weights and in the factor
#   wp         weights proportional to volume times developed share (1, 1, p), with the best factor for those weights
# Also checks, in exact fractions, the four-cell example of Remark 3.3 (cohort means free for one target, not the other).
# Parameters were fixed before the run; a few points had been worked out by hand (also with c = 1) when they were chosen.
# Run: python3 studies/runs/article3-figure.py   (seconds)
from fractions import Fraction as Fr
import numpy as np

tau2, cell = 1.0, 1.0


def variances(p, c):
    return np.array([c + cell, c + cell, c + cell / p])


def err(a, z, s2):
    return (1 - z) ** 2 * tau2 + z ** 2 * float(a @ (a * s2))


def best_z(a, s2):
    return tau2 / (tau2 + float(a @ (a * s2)))


def costs(p, c):
    s2 = variances(p, c)
    a = (1 / s2) / (1 / s2).sum()
    best = err(a, best_z(a, s2), s2)
    drop = np.array([.5, .5, 0.])
    mat, believed = np.ones(3) / 3, np.full(3, c + cell)
    wp = np.array([1, 1, p]) / (2 + p)
    return best, {'drop': 100 * (err(drop, best_z(drop, s2), s2) / best - 1),
                  'mature': 100 * (err(mat, best_z(mat, believed), s2) / best - 1),
                  'wp': 100 * (err(wp, best_z(wp, s2), s2) / best - 1)}


# ---- check of the closed form: a finite portfolio of J cohorts, mu unknown, solved as one linear system ----
def finite(p, c, J):
    s2 = variances(p, c)
    S = np.kron(np.eye(J), np.diag(s2) + tau2)                 # Cov of the 3J ultimates
    l = np.zeros(3 * J); l[:3] = tau2                           # covariance with mu_1
    one = np.ones(3 * J)
    Sl, S1 = np.linalg.solve(S, l), np.linalg.solve(S, one)
    d = Sl + (1 - Sl.sum()) * S1 / S1.sum()                     # best unbiased weights (Lemma 2.1)
    return float(d @ S @ d - 2 * d @ l + tau2)


worst = 0.0
for c in (0.0, 0.5):
    for p in (.2, .5, 1.0):
        V = 1 / (1 / variances(p, c)).sum()
        for J in (5, 50):
            worst = max(worst, abs(finite(p, c, J) - (tau2 * V / (tau2 + V) + V * V / (J * (tau2 + V)))))
        worst = max(worst, abs(costs(p, c)[0] - tau2 * V / (tau2 + V)))
assert worst < 1e-10
print(f'closed form against the full linear system (J = 5, 50; correction V^2/(J(tau^2+V))): largest gap {worst:.1e}')

for c in (0.0, 0.5):
    print(f'\n-- year part c = {c} --')
    print('p      best error   drop %   mature %   wp %')
    for p in (.2, .25, .4, .5, .6, .8, 1.0):
        best, k = costs(p, c)
        print(f'{p:<5}  {best:10.4f}  {k["drop"]:7.2f}  {k["mature"]:8.2f}  {k["wp"]:6.2f}')
print('\ncoordinates for pgfplots, p = 0.20 to 1.00 in steps of 0.05')
for c in (0.0, 0.5):
    for name in ('drop', 'mature', 'wp'):
        pts = ' '.join(f'({p:.2f},{costs(p, c)[1][name] + 0.0:.2f})' for p in [i / 20 for i in range(4, 21)])
        print(f'c={c} {name}: {pts.replace("-0.00", "0.00")}')


# ---- Remark 3.3: two cohorts x two periods, cells (1,1),(1,2),(2,1),(2,2), period weights 1/2, tau^2 = 1/8 ----
def solve(M, b):
    n = len(M); A = [r[:] + [v] for r, v in zip(M, b)]
    for i in range(n):
        p = next(r for r in range(i, n) if A[r][i]); A[i], A[p] = A[p], A[i]
        for r in range(n):
            if r != i:
                f = A[r][i] / A[i][i]; A[r] = [x - f * y for x, y in zip(A[r], A[i])]
    return [A[i][n] / A[i][i] for i in range(n)]


dot = lambda x, y: sum(a * b for a, b in zip(x, y))
mv = lambda M, x: [dot(r, x) for r in M]
h, q = Fr(1, 2), Fr(1, 8)
K = [[Fr(2), 0, 0, 0], [0, Fr(1), h, h], [0, h, Fr(2), 0], [0, h, 0, Fr(2)]]
K = [[Fr(v) for v in r] for r in K]
noise = [[K[i][j] - (q if i // 2 == j // 2 else 0) for j in range(4)] for i in range(4)]


def det(M):
    return M[0][0] if len(M) == 1 else sum((-1) ** j * M[0][j] * det([r[:j] + r[j + 1:] for r in M[1:]]) for j in range(len(M)))


minors = [det([r[:k] for r in noise[:k]]) for k in range(1, 5)]
assert all(m > 0 for m in minors)
A = [[h, 0], [h, 0], [0, h], [0, h]]
At = [list(c) for c in zip(*A)]
KA = [[dot(r, c) for c in At] for r in K]
M = [[dot(a, c) for c in zip(*KA)] for a in At]
print('\nRemark 3.3 example: noise covariance K - tau^2 BB\' has leading minors', ', '.join(str(m) for m in minors), '> 0')
for k in (0, 1):
    l = [q if i // 2 == k else Fr(0) for i in range(4)]
    one = [Fr(1)] * 4
    Sl, S1 = solve(K, l), solve(K, one)
    d = [a + (1 - sum(Sl)) * b / sum(S1) for a, b in zip(Sl, S1)]
    lA = [q if i == k else Fr(0) for i in range(2)]
    Ml, M1 = solve(M, lA), solve(M, [Fr(1)] * 2)
    c = [a + (1 - sum(Ml)) * b / sum(M1) for a, b in zip(Ml, M1)]
    dc = mv(A, c)
    diff = [a - b for a, b in zip(dc, d)]
    price, cellerr = dot(diff, mv(K, diff)), dot(d, mv(K, d)) - 2 * dot(d, l) + q
    print(f'target {k + 1}: c* = ({c[0]}, {c[1]}), K A c* = ({", ".join(str(v) for v in mv(K, dc))}), price {price} = {float(price):.4f} ({float(100 * price / cellerr):.2f} % of the cell error {cellerr})')
