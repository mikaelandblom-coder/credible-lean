"""Finding 57 with unequal volumes (studies/LOG.md S102, Finding 58).

At true rho = 0, normal cells, one pooled variance, volumes of a common shape over the years:
Var(rho-hat) = 2/(J(J-1)(T-1)) whatever the volumes (the sqrt(w_i w_j) weights cancel). The first-order
price of rho-hat is Var(rho-hat) * sum_j om_j E[(d rate_j/d rho)^2], the derivative taken through the
blend weights and through tau2-hat (eq. (39) on the common-rho table); Bühlmann–Straub's price is the
Prasad–Rao term of (tau2-hat, sigma2-hat). Prices in points of the blend floor (exposure-weighted MSE).
Part 1 checks the balanced law (ratio = 1/(JT - 1), CorrPrice.corrPrice_sub_bsPrice); part 2 finds the
worst multiple of 1/(JT - 1) by volume ratio; part 3 checks three worlds by Monte Carlo (unclipped rho-hat,
tau2-hat truncated at 0). The app's clipped fit is in zero-corr-unequal.js.
Run: python3 studies/runs/zero-corr-unequal.py
"""
import numpy as np

SIG2 = 36.0


def coef(v, t2, rho):
    """Rates = A @ means for the blend of Core.bestZ on K = diag(t2 + v) + rho sqrt(v_i v_j) off the diagonal."""
    J = len(v); sv = np.sqrt(v)
    K = np.diag(t2 + v) + rho * (np.outer(sv, sv) - np.diag(v))
    g = np.linalg.solve(K, np.ones(J)); b = g / g.sum(); s2 = 1 / g.sum()
    z = (1 - b) * t2 / (t2 + v - s2)
    return z[:, None] * np.eye(J) + (1 - z)[:, None] * b[None, :], K, b, z, s2


def floor_of(v, t2, om):
    _, K, b, z, s2 = coef(v, t2, 0)
    fl = z**2 * (K.diagonal() - t2) + (1 - z)**2 * (s2 - 2 * b * t2 + t2) + 2 * z * (1 - z) * (s2 - b * t2)
    return om @ fl


def prices(wt, t2, T):
    """First-order prices (points of the floor) of rho-hat and of BS's (tau2-hat, sigma2-hat); wt = cohort totals."""
    J = len(wt); W = wt.sum(); om = wt / W; v = SIG2 / wt; sv = np.sqrt(v); d = t2 + v
    den = W - (wt**2).sum() / W
    kap = (np.outer(wt * sv, wt * sv).sum() - (wt**2 * v).sum()) / (W * den)   # d tau2-hat / d rho
    A = lambda t, s, r: coef(s / wt, t, r)[0]
    h = 1e-6
    dR = (A(t2 + kap * h, SIG2, h) - A(t2 - kap * h, SIG2, -h)) / (2 * h)
    dT = (A(t2 + h, SIG2, 0) - A(t2 - h, SIG2, 0)) / (2 * h)
    dS = (A(t2, SIG2 * (1 + h), 0) - A(t2, SIG2 * (1 - h), 0)) / (2 * h * SIG2)
    Vs = 2 * SIG2**2 / (J * (T - 1))
    Aw = np.diag(wt) - np.outer(wt, wt) / W; Sg = np.diag(d)
    Vt = (2 * np.trace(Aw @ Sg @ Aw @ Sg) + (J - 1)**2 * Vs) / den**2; Cts = -(J - 1) * Vs / den
    Vr = 2 / (J * (J - 1) * (T - 1))
    q = lambda X, Y: (X * Y * d[None, :]).sum(1)
    bs = om @ (Vt * q(dT, dT) + 2 * Cts * q(dT, dS) + Vs * q(dS, dS))
    rh = om @ (Vr * q(dR, dR))
    F = floor_of(v, t2, om)
    return 100 * rh / F, 100 * bs / F


def world(J, k, R, T):
    wt = np.ones(J) * 500 * T; wt[:k] *= R
    return wt


def mc(wt, T, t2, N=40000, seed=3):
    rng = np.random.default_rng(seed); J = len(wt); w = wt / T
    W = wt.sum(); om = wt / W; den = W - (wt**2).sum() / W
    A0 = coef(SIG2 / wt, t2, 0)[0]; iu = np.triu_indices(J, 1)
    e0, e1, eo = [], [], []
    for _ in range(N):
        mu = rng.normal(0, np.sqrt(t2), J)
        X = mu[:, None] + rng.normal(0, 1, (J, T)) * np.sqrt(SIG2 / w)[:, None]
        m = X.mean(1); r = X - m[:, None]
        s2h = ((w[:, None] * r**2).sum(1) / (T - 1)).mean()
        Q = np.sqrt(np.outer(w, w)) * (r @ r.T)
        rho = Q[iu].sum() / (s2h * (T - 1) * len(iu[0]))
        def rate(rh):
            vh = s2h / wt; sv = np.sqrt(vh)
            Sig = np.diag(vh) + rh * (np.outer(sv, sv) - np.diag(vh))
            mw = (wt * m).sum() / W; c = Sig.diagonal() - (wt[:, None] * Sig).sum(0) / W
            th = max((wt * ((m - mw)**2 - c)).sum() / den, 1e-12)
            return coef(vh, th, rh)[0] @ m
        err = lambda x: om @ (x - mu)**2
        e0.append(err(rate(0.0))); e1.append(err(rate(rho))); eo.append(err(A0 @ m))
    e0, e1, eo = map(np.array, (e0, e1, eo)); F = eo.mean(); dd = e1 - e0
    return 100 * (e0.mean() - F) / F, 100 * dd.mean() / F, 200 * dd.std() / np.sqrt(N) / F


if __name__ == '__main__':
    print('1. Balanced check (J = 8, T = 5, tau2 = 0.01): ratio rho/BS against 1/(JT - 1)')
    from statistics import NormalDist
    qn = NormalDist().inv_cdf
    for sp in [0, 1, 2]:
        wt = np.array([500 * np.exp(sp * qn((j + .5) / 8)) for j in range(8)]) * 5
        r, b = prices(wt, 0.01, 5)
        print(f'   log-spread {sp}: rho {r:.2f}, BS {b:.2f} points, ratio {r / b:.3f} (1/(JT-1) = {1 / 39:.3f})')
    print('2. Worst multiple m = ratio*(JT - 1) over {k cohorts R times the rest}, J in 3,5,8,20, tau2 1e-4..10,'
          ' rho price >= 0.1 point')
    for Rmax in [10, 100, 1000, 1e6]:
        for T in [2, 5, 10]:
            best = (0,)
            for J in [3, 5, 8, 20]:
                for k in range(1, J):
                    for lR in np.linspace(0, np.log10(Rmax), 13):
                        for lt in np.linspace(-4, 1, 21):
                            r, b = prices(world(J, k, 10**lR, T), 10**lt, T)
                            if r >= 0.1 and r / b * (J * T - 1) > best[0]:
                                best = (r / b * (J * T - 1), r, b, J, k, 10**lR, 10**lt)
            m, r, b, J, k, R, t2 = best
            print(f'   ratio <= {Rmax:g}, T = {T:2d}: m = {m:5.1f} (rho {r:.2f}, BS {b:.2f}; J = {J}, {k} x {R:.0f}, tau2 = {t2:.4f})')
    print('3. Monte Carlo (normal cells, 40000 draws, unclipped rho-hat): first order | MC, points of the floor')
    for J, k, R, T, t2 in [(8, 0, 1, 5, 0.01), (20, 3, 100, 5, 0.001), (20, 3, 1000, 5, 0.0006), (5, 2, 215443, 2, 0.001)]:
        wt = world(J, k, R, T); r, b = prices(wt, t2, T); bm, rm, se = mc(wt, T, t2)
        print(f'   J = {J:2d}, {k} x {R}, T = {T}, tau2 = {t2}: first order rho {r:.2f} BS {b:.2f} | MC rho {rm:.2f} ± {se:.2f}, BS {bm:.2f}')
