"""Article 2, Section 7: when does a fitted credibility rate beat the portfolio average? (S201)

Balanced, normal, equally correlated cohorts (fixed correlation rho, v' = v (1 - rho); or a common shock with
equal loadings, v' = the own noise of a cohort mean), factor fitted as z^ = 1 - D^/S2 with n degrees of freedom
in D^: n = J (T-1) for the classical fit (rho = 0), n = (J-1)(T-1) when the common part is removed as well.
Claim: untruncated, J > 3, the fitted rate beats the average iff z > 1/(1 + sqrt((J-3)/(2c))), c = 1 + (J-1)/n,
that is tau^2/v' > sqrt(2c/(J-3)).
  1  The thresholds in z, and the threshold of the truncated fit by quadrature over the two chi-square laws.
  2  Balanced, simulated from raw period data under both noise models: at the untruncated threshold, average = fit.
  3  Unequal volumes, with and without correlation: the crossing point tau^2 of the simulated errors (truncated
     fits; normal, and gamma data with excess kurtosis 3), in units of D = mean noise variance - mean noise covariance of the cohort means, against part 1.
  4  The same runs, the common-part fit against the portfolio average of its own fitted noise table (generalized least
     squares, the fit with tau^2^ set to 0) instead of the volume-weighted mean: what is left is credibility alone.
Run: python3 studies/runs/article2-worth.py [data sets in part 3, default 12000]   (numpy; output article2-worth.out.txt)
"""
import math, os, sys
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from multiprocessing import Pool
import numpy as np

N3 = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
C = lambda J, n: 1 + (J - 1) / n
snr_cut = lambda J, n: math.sqrt(2 * C(J, n) / (J - 3))          # tau^2 / v' at the untruncated threshold
to_z = lambda x: x / (1 + x)


def chi2_grid(k, m=1500):
    """nodes and weights for chi-square(k)/k, trapezoid in the logarithm"""
    lo, hi = -40 / min(k, 40) - 9 / math.sqrt(k), math.log(1 + 14 / math.sqrt(k) + 40 / k)
    u = np.linspace(lo, hi, m)
    logd = 0.5 * k * (math.log(k / 2) + u) - 0.5 * k * np.exp(u) - math.lgamma(k / 2)
    p = np.exp(logd) * (u[1] - u[0])
    return np.exp(u), p


def excess(J, n, z, truncated):
    """E (z^ - z)^2 S2 with s = tau^2 + v' = 1 (times (J-1)/J: distance to the best rule)"""
    a, pa = chi2_grid(J - 1)
    d, pd = chi2_grid(n)
    zh = 1 - (1 - z) * d[None, :] / a[:, None]
    if truncated:
        zh = np.maximum(zh, 0)
    return float((((zh - z) ** 2) * a[:, None] * pa[:, None] * pd[None, :]).sum())


def cut_truncated(J, n):
    lo, hi = 1e-4, 0.95                                            # the average has excess z^2 s
    for _ in range(40):
        z = (lo + hi) / 2
        lo, hi = (z, hi) if excess(J, n, z, True) > z * z else (lo, z)
    return z


print("1. Balanced, normal: the fitted rate beats the portfolio average when z exceeds")
print("      J  T | classical fit (rho = 0): untruncated  truncated | one common part fitted too: untruncated  truncated")
for T in (3, 5, 10):
    for J in (4, 6, 10, 20, 30, 100):
        n1, n2 = J * (T - 1), (J - 1) * (T - 1)
        print(f"    {J:3d} {T:2d} |  {to_z(snr_cut(J, n1)):.3f}  {cut_truncated(J, n1):.3f}  |  {to_z(snr_cut(J, n2)):.3f}  {cut_truncated(J, n2):.3f}")
print("   check of the quadrature: untruncated, J = 10, T = 5, z = 0.5:"
      f" {excess(10, 40, .5, False):.5f}, closed form {(.25) * 2 * C(10, 40) / 7:.5f}")
print("   three cohorts or two, T = 5 (untruncated infinite): truncated threshold"
      f" J = 3: {cut_truncated(3, 12):.3f}, J = 2: {cut_truncated(2, 8):.3f}")

print("\n2. Balanced, simulated from raw data, T = 5, v = 1, 400000 data sets; tau^2 at the untruncated threshold with a common part fitted")
print("     model  J | error of: average, untruncated, truncated, best (+- 2 SE of average - untruncated)")
rng = np.random.default_rng(201)
for model in ("M2 rho=0.6", "shock c=2"):
    for J in (6, 10):
        T, n, reps = 5, (J - 1) * 4, 400000
        if model.startswith("M2"):
            own, common = math.sqrt(T * 0.4), math.sqrt(T * 0.6)
        else:
            own, common = math.sqrt(T), math.sqrt(2)
        vp = own**2 / T
        tau2 = vp * snr_cut(J, n)
        z = tau2 / (tau2 + vp)
        out = []
        for _ in range(8):
            m = reps // 8
            lev = math.sqrt(tau2) * rng.standard_normal((m, J))
            x = lev[:, :, None] + own * rng.standard_normal((m, J, T)) + common * rng.standard_normal((m, 1, T))
            mean = x.mean(2)
            r = x - mean[:, :, None]
            g = mean.mean(1, keepdims=True)
            S2 = ((mean - g) ** 2).sum(1) / (J - 1)
            diag = (r**2).sum((1, 2)) / (J * T * (T - 1))
            off = ((r.sum(1) ** 2).sum(1) - (r**2).sum((1, 2))) / (J * (J - 1) * T * (T - 1))
            zh = 1 - (diag - off) / S2
            f = lambda q: ((g + q[:, None] * (mean - g) - lev) ** 2).mean(1)
            out.append(np.stack([f(0 * zh), f(zh), f(np.maximum(zh, 0)), f(0 * zh + z)]))
        e = np.concatenate(out, 1)
        se = 2 * (e[0] - e[1]).std() / math.sqrt(e.shape[1])
        print(f"   {model:10s} {J:2d} | {e[0].mean():.4f} {e[1].mean():.4f} {e[2].mean():.4f} {e[3].mean():.4f} (+-{se:.4f})")

print(f"\n3. Unequal volumes, T = 5, normal, equal sigma, {N3} data sets, the same draws for every tau^2.")
print("   Volumes: geometric from 1 to R over the cohorts, times a period factor exp(0.3 N(0,1)); one volume table per J, R.")
print("   Average: volume-weighted mean. Classical: Buhlmann-Straub, pooled variance, truncated. Common part: best linear unbiased")
print("   predictor with one fitted correlation (M2) or one shock covariance (shock), clipped, tau^2 truncated.")
print("   Crossing: tau^2/D where the error equals the average's (averaged over cohorts | weighted by volume); +- 2 SE from 10 batches.")
print("   Last columns: the balanced thresholds in the same unit, untruncated and truncated (common part fitted).")


def world(args):
    J, R, model, par, reps, law = args
    rng = np.random.default_rng([201, J, R])
    T = 5
    draw = rng.standard_normal if law == "normal" else (lambda size: (rng.standard_gamma(2.0, size) - 2) / math.sqrt(2))
    w = np.exp(np.linspace(0, math.log(R), J))[:, None] * np.exp(0.3 * rng.standard_normal((J, T)))
    w *= J * T / w.sum()
    W = w.sum(1)
    a = w / W[:, None]
    x = W / W.sum()
    S = np.sqrt(w) @ np.sqrt(w).T
    G = S / np.outer(W, W)                                        # (M2): Sigma = sigma^2 (rho off, 1 on) * G
    Aa = a @ a.T                                                  # shock: g_ij
    sig2 = float(T)
    if model == "M2":
        Sig = sig2 * G * (par + (1 - par) * np.eye(J))
    else:
        Sig = par * Aa + np.diag(sig2 / W)
    D = np.trace(Sig) / J - (Sig.sum() - np.trace(Sig)) / (J * (J - 1))
    eps = draw((reps, J, T)) * np.sqrt(sig2 / w)
    com = draw((reps, 1, T))
    e = eps * math.sqrt(1 - par) + com * np.sqrt(par * sig2 / w) if model == "M2" else eps + com * math.sqrt(par)
    ebar = (a * e).sum(2)
    r = e - ebar[:, :, None]
    L = draw((reps, J))
    s2 = (w * r**2).sum((1, 2)) / (J * (T - 1))
    if model == "M2":
        q = np.sqrt(w) * r
        Q = (q.sum(1) ** 2).sum(1) - (q**2).sum((1, 2))
        F = T - 2 + S**2 / np.outer(W, W)
        rho = np.clip(Q / (s2 * (F.sum() - np.trace(F))), 0, 0.99)
        Sh = (s2[:, None, None] * G) * (rho[:, None, None] + (1 - rho)[:, None, None] * np.eye(J))
    else:
        dsum = T - 2 + T * Aa
        R2 = r @ r.transpose(0, 2, 1)
        off = R2 / dsum
        c = np.maximum((off.sum((1, 2)) - np.trace(off, axis1=1, axis2=2)) / (J * (J - 1)), 0)
        # pooled own noise from sum w r^2 = alpha C + beta s^2
        al = (w * (1 - 2 * a + (a**2).sum(1, keepdims=True))).sum()
        be = J * (T - 1)
        so = np.maximum((s2 * J * (T - 1) - al * c) / be, 0.02 * s2)
        Sh = c[:, None, None] * Aa + so[:, None, None] * np.diag(1 / W)
    dg = np.trace(Sh * np.diag(x), axis1=1, axis2=2)
    corr = dg - np.einsum("i,nij,j->n", x, Sh, x)
    corr0 = s2 * ((x / W).sum() - (x * x / W).sum())
    den = 1 - (x * x).sum()
    scale = snr_cut(J, (J - 1) * (T - 1)) * D
    grid = np.array([0.02, 0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.8, 1.0, 1.3, 1.7, 2.2, 3.0, 4.0])
    res = np.zeros((len(grid), 4, 2, 10))
    s0 = np.linalg.inv(Sh).sum(2)                                  # Sh^-1 1: weights of the fitted table's own average
    for k, f in enumerate(grid):
        lev = L * math.sqrt(f * scale)
        m = lev + ebar
        avg = (m @ x)[:, None]
        B = ((m - avg) ** 2) @ x
        t0 = np.maximum((B - corr0) / den, 0)
        z = t0[:, None] / (t0[:, None] + s2[:, None] / W)
        zz = np.where(t0[:, None] > 0, z, W)
        cl = (1 - z) * ((zz * m).sum(1) / zz.sum(1))[:, None] + z * m
        t1 = np.maximum((B - corr) / den, 0)
        K = Sh + t1[:, None, None] * np.eye(J)
        sol = np.linalg.solve(K, np.stack([m, np.ones_like(m)], 2))
        mu = sol[:, :, 0].sum(1) / sol[:, :, 1].sum(1)
        bl = mu[:, None] + t1[:, None] * (sol[:, :, 0] - mu[:, None] * sol[:, :, 1])
        gls = ((m * s0).sum(1) / s0.sum(1))[:, None]
        for i, p in enumerate((avg, cl, bl, gls)):
            err = (p - lev) ** 2
            for h, wt in enumerate((np.full(J, 1 / J), x)):
                res[k, i, h] = (err @ wt).reshape(10, -1).mean(1)
    tau = grid * scale / D

    def cross(dif):                                                # dif = fit - average, positive below the crossing
        neg = np.where(dif < 0)[0]
        if len(neg) == 0:
            return math.inf
        k = neg[0]
        if k == 0:
            return -tau[0]
        return tau[k - 1] + (tau[k] - tau[k - 1]) * dif[k - 1] / (dif[k - 1] - dif[k])

    txt, val = [], []
    for i in (1, 2):
        for h in (0, 1):
            d = res[:, i, h] - res[:, 0, h]
            b = np.array([cross(d[:, j]) for j in range(10)])
            c0 = cross(d.mean(1))
            txt.append(f" <{-c0:4.2f}       " if c0 < 0 else f"{c0:5.2f} +-{2 * b.std(ddof=1) / math.sqrt(10):4.2f}")
            val.append(abs(c0))
    own = []
    for h in (0, 1):
        d = res[:, 2, h] - res[:, 3, h]
        b, c0 = np.array([cross(d[:, j]) for j in range(10)]), cross(d.mean(1))
        own.append((c0, 2 * b.std(ddof=1) / math.sqrt(10)))
    ratio0 = res[0, 3, 0].mean() / res[0, 0, 0].mean()             # its error against the volume-weighted mean, smallest tau^2
    cut = snr_cut(J, (J - 1) * (T - 1))
    line = (f"   {model:5s} {par:3.1f} {law:6s} J={J:2d} R={R:3d} | {txt[0]} | {txt[1]} || {txt[2]} | {txt[3]} || {cut:.2f} {CT[J]:.2f}"
            f"{'  * classical above untruncated' if max(val[:2]) > cut else ''}{'  ** common part above' if max(val[2:]) > cut else ''}")
    line4 = (f"   {model:5s} {par:3.1f} {law:6s} J={J:2d} R={R:3d} | {own[0][0]:5.2f} +-{own[0][1]:4.2f} | {own[1][0]:5.2f} +-{own[1][1]:4.2f} || {cut:.2f} {CT[J]:.2f}"
             f" | {ratio0:5.2f}{'  * above untruncated' if max(own[0][0], own[1][0]) > cut else ''}")
    return line, val[0] / cut, val[2] / cut, max(val[2:]) / CT[J], line4, own[0][0] / cut, own[0][0] / CT[J], own[1][0] / cut


CT = {}
for J in (6, 10, 30):
    q = cut_truncated(J, (J - 1) * 4)
    CT[J] = q / (1 - q)

if __name__ == "__main__":
    print("   ('<' : the fit already wins at the smallest tau^2 tried)")
    print("   model            volumes  | classical: cohorts | volume    || common part: cohorts | volume    || balanced: untr. trunc.")
    noise = (("M2", 0.0), ("M2", 0.3), ("M2", 0.6), ("shock", 1.0))
    jobs = [(J, R, m, q, N3, "normal") for J in (6, 10, 30) for R in (1, 10, 100) for m, q in noise]
    jobs += [(J, 10, m, q, N3, "gamma") for J in (6, 10, 30) for m, q in noise]
    with Pool(4) as pool:
        res = pool.map(world, jobs, chunksize=1)
    for line, *_ in res:
        print(line)
    print(f"   Worlds: {len(res)}. Largest crossing (cohort average) over the untruncated balanced threshold:"
          f" classical {max(a[1] for a in res):.2f}, common part {max(a[2] for a in res):.2f}")
    print(f"   Largest crossing of the common-part fit over the truncated balanced threshold: {max(a[3] for a in res):.2f}")
    print("\n4. The common-part fit against the average with its own fitted noise table (tau^2^ = 0 in the same fit); same data as part 3.")
    print("   model            volumes  | crossing: cohorts | volume      || balanced: untr. trunc. | error of that average / volume-weighted mean, smallest tau^2")
    for a in res:
        print(a[4])
    print(f"   Largest crossing over the untruncated balanced threshold: cohort average {max(a[5] for a in res):.2f}, volume-weighted {max(a[7] for a in res):.2f};"
          f" over the truncated one, cohort average {max(a[6] for a in res):.2f}")
