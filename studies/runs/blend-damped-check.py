"""EXPLORATION, no protocol: numbers behind Finding 196 (the blend, one factor per cohort, on a working covariance table).
Parts A and B repeat checks whose results were seen before this script; part C was written before its numbers were seen, but no
result was named in advance that would count for or against anything. Every error is exact given the working table (second moments);
only the tables are drawn. "Loss" = total error of the blend over that of the average it starts from, minus one.
  A  the two Lean examples in exact fractions, also with the credibility-weighted average in place of the GLS average
  B  independent cohorts, true variances, table damped halfway: largest loss of the app's blend found by hill climbing over
     variances and rank-two tables (a lower limit for the worst case only)
  C  tables estimated from T normal periods (variances known), damped halfway: how often and by how much the app's blend loses to its
     average, and its error against the blend around the credibility-weighted average (same factors, scaled down if above the cap)
Run: python3 studies/runs/blend-damped-check.py   (needs numpy; under a minute)
"""
from fractions import Fraction as F
import numpy as np

rng = np.random.default_rng(196)


def exact(K, t, a, z):
    q = lambda x, y: sum(x[i] * K[i][j] * y[j] for i in range(3) for j in range(3))
    av, e = 3 * q(a, a) - 2 * t + 3 * t, 0
    for j in range(3):
        c = [(i == j) - a[i] for i in range(3)]
        e += z[j] ** 2 * q(c, c) - 2 * z[j] * t * (1 - a[j]) + 2 * z[j] * q(c, a)
    return av, av + e


def total(K, t, a, z):
    """Total error of the average and of the blend around it; batches of K-hat (rows of a, z), one or many K."""
    J = a.shape[1]
    C = np.eye(J) - a[:, None, :]
    KC = C @ K
    g = (KC * C).sum(2)
    x = (KC * a[:, None, :]).sum(2)
    av = J * ((a[:, None, :] @ K)[:, 0] * a).sum(1) + (J - 2) * t
    return av, av + (z * z * g - 2 * z * t * (1 - a) + 2 * z * x).sum(1)


def app(Kh, t):
    J = Kh.shape[1]
    a = np.linalg.solve(Kh, np.ones((len(Kh), J, 1)))[:, :, 0]
    a = a / a.sum(1, keepdims=True)
    C = np.eye(J) - a[:, None, :]
    return a, t * (1 - a) / ((C @ Kh) * C).sum(2)


def recentred(Kh, t, z):
    z = np.maximum(z, 0)
    a = z / z.sum(1, keepdims=True)
    C = np.eye(Kh.shape[1]) - a[:, None, :]
    g = ((C @ Kh) * C).sum(2)
    k = np.minimum(1, t * (z * (1 - a)).sum(1) / (z * z * g).sum(1))
    return a, z * k[:, None]


print("A  exact examples: average, blend, loss")
ex = [("every difference right", [[34, 32, 22], [32, 34, 22], [22, 22, 16]], F(1),
       [F(3, 10), F(3, 10), F(2, 5)], [F(7, 18), F(7, 18), F(1, 3)]),
      ("independent, halfway", [[F(3, 2), 0, 0], [0, F(289, 2), 0], [0, 0, F(289, 2)]], F(1, 2),
       [F(457, 487), F(15, 487), F(15, 487)], [F(1, 15), F(118, 34933), F(118, 34933)])]
for name, K, t, a, z in ex:
    for lab, b in (("GLS average", a), ("average by z", [x / sum(z) for x in z])):
        av, e = exact(K, t, b, z)
        print(f"   {name:24s} {lab:13s} {float(av):9.4f} {float(e):9.4f} {float(e / av - 1):+9.5f}")

print("B  largest loss found, independent cohorts, theta = 1/2, tau^2 = 1")
for J in (3, 4, 6):
    N = 2000
    D, B = np.exp(2 * rng.normal(size=(N, J))), rng.normal(size=(N, J, 2))

    def loss(D, B):
        U = B / np.linalg.norm(B, axis=2, keepdims=True)
        s = np.sqrt(D)
        I = np.eye(J)
        a, z = app(.5 * (U @ U.transpose(0, 2, 1)) * s[:, :, None] * s[:, None, :] + (.5 * D[:, :, None] + 1) * I, 1.)
        av, e = total((D[:, :, None] + 1) * I, 1., a, z)
        return np.where(np.isfinite(e), e / av - 1, -9)
    f = loss(D, B)
    for _ in range(700):
        s = .5 * rng.random((N, 1)) ** 3
        D2 = np.clip(D * np.exp(s * rng.normal(size=D.shape)), 1e-3, 1e3)
        B2 = B + s[:, :, None] * rng.normal(size=B.shape)
        g = loss(D2, B2)
        k = g > f
        D[k], B[k], f[k] = D2[k], B2[k], g[k]
    print(f"   J = {J}: {f.max():+.5f}")

print("C  tables from T periods, theta = 1/2, volumes 1:10 (log-uniform), 2000 tables per row, tau^2 = 1")
print("   noise           z     J   T | app's blend loses, share; mean and largest loss | error by z / app's, mean | by z loses, share")
for noise in ("independent", "equal 0.3", "shock, uneven"):
    for zbar in (.1, .5):
        for J, T in ((6, 5), (6, 20), (30, 5), (30, 20)):
            N = 2000 if J == 6 else 400
            w = np.exp(rng.uniform(0, np.log(10), J))
            v = (1 - zbar) / zbar * w.mean() / w
            s = np.sqrt(v)
            if noise == "independent":
                V = np.diag(v)
            elif noise == "equal 0.3":
                V = np.outer(s, s) * (.3 + .7 * np.eye(J))
            else:                              # a yearly shock as large as the mean noise variance, loadings 0.7 to 1.3
                l = np.sqrt(v.mean()) * rng.uniform(.7, 1.3, J)
                V = np.diag(v) + np.outer(l, l)
            d = np.sqrt(np.diag(V))
            X = rng.normal(size=(N, T, J)) @ np.linalg.cholesky(V).T
            X = X - X.mean(1, keepdims=True)
            S = X.transpose(0, 2, 1) @ X
            e = np.sqrt(np.einsum('nii->ni', S))
            S = S / e[:, :, None] / e[:, None, :] * np.outer(d, d)
            Kh = .5 * S + .5 * np.diag(d * d) + np.eye(J)
            K = V + np.eye(J)
            a, z = app(Kh, 1.)
            av, m = total(K, 1., a, z)
            a2, z2 = recentred(Kh, 1., z)
            av2, m2 = total(K, 1., a2, z2)
            r = m / av - 1
            print(f"   {noise:14s} {zbar:.1f} {J:4d} {T:3d} | {np.mean(r > 1e-12):6.3f} {r.mean():+.4f} {r.max():+.4f}"
                  f" | {np.mean(m2) / np.mean(m):.4f} | {np.mean(m2 > av2 * (1 + 1e-12)):.3f}")
