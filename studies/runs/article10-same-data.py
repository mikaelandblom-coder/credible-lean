"""S222: k fitted on the same data, the cohort itself included: the share of the gain lost on normal and on skewed claims. For article 10.

PROTOCOL, written and committed before the first run (2026-12-23). Seen before: the exact normal formula agrees with simulation (scratch run, J = 6, 15, 30), and a balanced table by quadrature-like simulation
  (z = 1/2, five periods: 27 % lost with 6 cohorts, 12 % with 20). The code was tried on law NN only, other seed, a tenth of the draws. Nothing on skewed data has been seen.
Theory (normal data, independent cohorts, noise sigma^2/w, average estimated): the share lost against the average is a weighted mean of E[zeta^2 (1 - zhat/z)^2] and, against own experience, of
  E[zeta^2 (1 - (1-zhat)/(1-z))^2], zeta^2 the squared standardised contrast; no such theorem without normality.
Question. How far is the actual share lost on skewed claims from the normal one, for the portfolio sum (volume-weighted and unweighted) and for the smallest and the largest cohort?
Worlds. J = 10, 20, 40; T = 5 periods of equal volume; volumes per cohort spread evenly on a log scale over a factor 30; tau^2 = 1 and sigma^2 such that the cohort of median volume has z = 0.2, 0.5 or 0.8; level mean 5.
  Laws: NN normal levels, normal noise; NG normal levels, noise gamma with skewness 3 / sqrt(relative volume) per cell; GN gamma levels (skewness 2, exponential shape), normal noise; GG both. 9 x 4 = 36 worlds, all reported.
Fit. Buehlmann-Straub: sigma^2 within, tau^2 from the volume-weighted between sum, truncated at 0, average credibility-weighted. True parameters otherwise.
Scores. Share lost = (MSE fit - MSE best)/(MSE simple - MSE best) from the same draws; best = the same rule with the true k (the best linear rule). 200 000 draws, seed 222, standard errors from 100 blocks.
PRIMARY. The unweighted portfolio sum, against the average and against own experience: GG against NN, world by world.
Counts against using the normal formula as a guide: GG's share lost above twice NN's (either benchmark) in more than a quarter of the 9 designs. Counts against "still worth it": share lost above 100 % where NN is below.
Also checked: NN against the exact formula (evaluated on the draws), which must agree within 3 standard errors in at least 51 of the 54 comparisons printed (9 designs, sum and two cohorts, two benchmarks).
Run: python3 studies/runs/article10-same-data.py   (about two minutes; output article10-same-data.out.txt)
"""
import os
import numpy as np, scipy.linalg as sl

HERE = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(222)
R, BL, T = 200_000, 100, 5
out = []


def P(s=''):
    out.append(s); print(s, flush=True)


def gam(skew, size):
    """Standardised gamma variables (mean 0, variance 1) with the given skewness."""
    a = 4 / np.asarray(skew, float) ** 2
    return (rng.gamma(a, 1.0, size) - a) / np.sqrt(a)


def draw(J, w, s2, law, n):
    u = rng.normal(size=(n, J)) if law[0] == 'N' else gam(2.0, (n, J))
    sd = np.sqrt(s2 / w)                      # per cell: volume w per period
    if law[1] == 'N':
        e = rng.normal(size=(n, J, T))
    else:
        sk = 3 / np.sqrt(w / np.median(w))
        e = gam(sk[None, :, None], (n, J, T))
    return u, u[:, :, None] + sd[None, :, None] * e


def rule(m, W, k):
    z = W / (W + k[:, None])                  # k = inf gives z = 0
    s = z.sum(1, keepdims=True)
    avg = (W * m).sum(1, keepdims=True) / W.sum()
    mu = np.where(s > 0, (z * m).sum(1, keepdims=True) / np.where(s > 0, s, 1), avg)
    return z * m + (1 - z) * mu, avg


def world(J, zmed, law):
    w = 30 ** (np.arange(J) / (J - 1))
    W = T * w
    s2 = np.median(W) * (1 - zmed) / zmed
    N = sl.null_space(np.ones((1, J)))
    d, U = sl.eigh(N.T @ np.diag(s2 / W) @ N, N.T @ N); N = N @ U
    acc = []
    form = []
    for b in range(BL):
        u, x = draw(J, w, s2, law, R // BL)
        m = x.mean(2)
        sh = (w[None, :, None] * (x - m[:, :, None]) ** 2).sum((1, 2)) / (J * (T - 1))
        mu = (W * m).sum(1, keepdims=True) / W.sum()
        t2 = np.maximum(((W * (m - mu) ** 2).sum(1) - (J - 1) * sh) / (W.sum() - (W ** 2).sum() / W.sum()), 0)
        with np.errstate(divide='ignore'):
            kh = np.where(t2 > 0, sh / np.where(t2 > 0, t2, 1), np.inf)
        fit, avg = rule(m, W, kh)
        best, _ = rule(m, W, np.full(len(m), s2))
        E = np.stack([((p - u) ** 2).mean(0) for p in (fit, best, avg, m)])          # 4 x J
        acc.append(E)
        if law == 'NN':
            eta = m @ N
            r = kh / s2
            with np.errstate(invalid='ignore'):
                g = np.where(np.isfinite(r)[:, None], 1 / (1 / np.where(np.isfinite(r), r, 1)[:, None] + d), 1 / d)
            ex = ((g - 1 / (1 + d)) ** 2 * eta ** 2).mean(0)                          # per direction
            form.append((N.T * (s2 / W)) ** 2 * ex[:, None])
    acc = np.array(acc)
    def share(sel):
        e = acc[:, :, sel].sum(2)
        t = e.mean(0)
        res = []
        for c in (2, 3):
            v = (t[0] - t[1]) / (t[c] - t[1])
            res.append((v, ((e[:, 0] - e[:, 1]) - v * (e[:, c] - e[:, 1])).std(ddof=1) / BL ** .5 / (t[c] - t[1])))
        return res
    sels = {'sum': np.arange(J), 'small': np.array([0]), 'large': np.array([J - 1])}
    rs = {k: share(v) for k, v in sels.items()}
    if law == 'NN':
        f = np.array(form).mean(0).sum(0)
        t = acc.mean(0)
        chk = []
        for k, v in sels.items():
            for i, c in enumerate((2, 3)):
                chk.append((f[v].sum() / (t[c, v].sum() - t[1, v].sum()) - rs[k][i][0]) / rs[k][i][1])
        return rs, chk
    return rs, None


def main():
    P('S222: share of the gain lost (%, standard error) when k is fitted on the same data, cohort included. T = 5, volumes over a factor 30')
    P(f"{'J':>3s} {'z':>4s} law | {'sum, against average':>21s} {'against own':>14s} | {'smallest, average':>18s} {'own':>14s} | {'largest, average':>18s} {'own':>14s}")
    chk, worse, crossed, tab = [], 0, 0, {}
    for J in (10, 20, 40):
        for z in (.2, .5, .8):
            for law in ('NN', 'NG', 'GN', 'GG'):
                rs, c = world(J, z, law)
                if c: chk += c
                tab[J, z, law] = rs
                f = lambda k: ' '.join(f"{100*v:8.1f} ({100*s:4.1f})" for v, s in rs[k])
                P(f"{J:3d} {z:4.1f}  {law} | {f('sum'):>36s} | {f('small'):>33s} | {f('large'):>33s}")
            a, b = tab[J, z, 'NN']['sum'], tab[J, z, 'GG']['sum']
            worse += any(b[i][0] > 2 * a[i][0] for i in (0, 1)); crossed += any(b[i][0] > 1 >= a[i][0] for i in (0, 1))
    P(f"\nPRIMARY: designs where GG loses more than twice NN's share against either simple rate: {worse} of 9; designs where GG passes 100 % and NN does not: {crossed} of 9")
    chk = np.array(chk)
    P(f"Exact formula against simulation, NN: {np.sum(np.abs(chk) <= 3)} of {len(chk)} within 3 standard errors, largest {np.abs(chk).max():.2f}")
    open(os.path.join(HERE, 'article10-same-data.out.txt'), 'w').write('\n'.join(out) + '\n')


main()
