"""Numbers of chapter 5: unequal histories, groups, crossed levels. All macros start with "v." (unique in the book).

Every premium comes from the formula the chapter states and is asserted against the bordered system of chapter 2.
`python3 ch05.py --redraws` also prints how often a portfolio drawn from the design has a negative cost
(other random numbers than the book's; not part of the check, since numpy does not fix its streams).
"""
import sys
import numpy as np
from common import *

o0 = Out("ch05")


def o(key, x, nd=2):
    return o0("v." + key, x, nd)


KAPPA, W0 = SIGMA2 / TAU2, SIGMA2 / SIGMA02
assert KAPPA == 10 and W0 == 30
al = cells(); J = 10; I = np.eye(J)
coh = [[c for c in al if c["cohort"] == j + 1] for j in range(J)]
reg = np.array([int(c[0]["region"]) for c in coh]); typ = np.array([int(c[0]["type"]) for c in coh])
REG = np.array([reg == k for k in (1, 2, 3)], float).T


def value(c, *extra):
    return c["mean"] + c["level"] + c["noise"] + sum(c[k] for k in extra)


def rule(K, C, v0, j=None, ell=None):
    """Best rule for cohort j (or for a target with covariances ell with the means and variance v0)."""
    ell = C[:, j] if ell is None else ell
    d, _ = best(K, ell)
    return d, mse(d, K, ell, C[j, j] if v0 is None else v0)


def blend(v, t2):
    """Independent cohorts: factors, weights of the collective estimate."""
    z = t2 / (t2 + v)
    return z, z / z.sum()


def two_steps(y, v, g, t2, g2):
    """Result 3 (groups). g: group label per cohort."""
    z = t2 / (t2 + v); ks = sorted(set(g))
    zk = np.array([z[g == k].sum() for k in ks]); yk = np.array([z[g == k] @ y[g == k] / z[g == k].sum() for k in ks])
    Z = g2 / (g2 + t2 / zk); mu = Z @ yk / Z.sum(); G = Z * yk + (1 - Z) * mu
    mG = g2 * (1 - Z) + g2 * (1 - Z) ** 2 / Z.sum()
    i = np.array([ks.index(k) for k in g])
    return dict(z=z, zk=zk, yk=yk, Z=Z, mu=mu, G=G, mG=mG, P=z * y + (1 - z) * G[i], m=t2 * (1 - z) + (1 - z) ** 2 * mG[i])


# ---------- 1. Unequal histories: mean + level + noise + yearly, years first to last ----------
hs = [c for c in al if c["first"] <= c["year"] <= c["last"]]
eff = lambda c: c["volume"] * W0 / (c["volume"] + W0)
for v_, e in ((6, 5), (7.5, 6), (20, 12)):
    assert np.isclose(eff(dict(volume=v_)), e) and any(c["volume"] == v_ for c in al)
yc = np.array([value(c, "yearly") for c in hs])
T = np.array([sum(c["cohort"] == j + 1 for c in hs) for j in range(J)])
W = np.array([sum(c["volume"] for c in hs if c["cohort"] == j + 1) for j in range(J)])
E = np.array([sum(eff(c) for c in hs if c["cohort"] == j + 1) for j in range(J)])
Ae, Aw = mean_matrix(hs, eff), mean_matrix(hs); ye, yw = Ae @ yc, Aw @ yc
Kc = cell_cov(hs, yearly=True); Ke, Kw = Ae @ Kc @ Ae.T, Aw @ Kc @ Aw.T; C = TAU2 * I
assert np.allclose(Ke, C + np.diag(SIGMA2 / E))
z, b = blend(SIGMA2 / E, TAU2); mu = b @ ye; P = z * ye + (1 - z) * mu
zc, bc = blend(SIGMA2 / W, TAU2); muc = bc @ yw; Pc = zc * yw + (1 - zc) * muc   # classical: volume alone
o("h.mu", mu); o("h.zsum", z.sum(), 3); o("h.muc", muc); o("h.zcsum", zc.sum(), 3)
loss = []
for j in range(J):
    d, m = rule(Ke, C, None, j)
    assert np.isclose(d @ ye, P[j]) and np.isclose(m, TAU2 * (1 - z[j]) * (1 + (1 - z[j]) / z.sum()))
    # result 1: nothing is lost by the precision-weighted means
    lc = np.array([TAU2 * (c["cohort"] == j + 1) for c in hs])
    assert np.isclose(mse(best(Kc, lc)[0], Kc, lc), m)
    dc = zc[j] * I[j] + (1 - zc[j]) * bc; mt = mse(dc, Kw, C[:, j]); mk = mse(zc[j] * I[j], Kw, C[:, j])
    said = TAU2 * (1 - zc[j]) * (1 + (1 - zc[j]) / zc.sum())
    ceil = T[j] * W0 / (T[j] * W0 + KAPPA)
    assert z[j] < ceil
    k = f"h{j+1}."
    o(k + "T", f"{T[j]:g}"); o(k + "W", f"{W[j]:g}"); o(k + "E", E[j]); o(k + "z", z[j], 3); o(k + "zc", zc[j], 3); o(k + "ceil", ceil, 3)
    o(k + "y", ye[j]); o(k + "yc", yw[j]); o(k + "P", P[j]); o(k + "Pc", Pc[j])
    # estimated mean: best, classical (true), classical (stated); then the same three with the mean known
    o(k + "m", m, 0); o(k + "mc", mt, 0); o(k + "said", said, 0)
    o(k + "known", TAU2 * (1 - z[j]), 0); o(k + "knownc", mk, 0); o(k + "knownsaid", TAU2 * (1 - zc[j]), 0)
    o(k + "loss", 100 * (mt / m - 1), 1); o(k + "knownloss", 100 * (mk / (TAU2 * (1 - z[j])) - 1), 1)
    loss.append(mt / m)
o("h.lossmax", 100 * (max(loss) - 1), 1)
for t in (1, 2, 6):
    o(f"h.ceil{t}", t * W0 / (t * W0 + KAPPA), 3)
o("h.same", 26 / (26 + KAPPA), 3); o("h.samem", TAU2 * KAPPA / (26 + KAPPA), 0)
assert W[0] == W[4] == 26 and T[0] == 2 and T[4] == 6
# cohort 1 by hand: its two observations
for c in hs:
    if c["cohort"] == 1:
        assert c["volume"] == 13
        o(f"h.c1.y{c['year']:.0f}", value(c, "yearly"))
o("h.eff13", 13 * W0 / (13 + W0))
o("h.uneven", sum(w * W0 / (w + W0) for w in (25, .2, .2, .2, .2, .2)))
for c in hs:                                         # Appendix B: the costs behind the own means
    o(f"cost.{c['cohort']:.0f}.{c['year']:.0f}", value(c, "yearly"))
d4 = zc[3] * I[3] + (1 - zc[3]) * bc
o("h4.under", mse(d4, Kw, C[:, 3]) / (TAU2 * (1 - zc[3]) * (1 + (1 - zc[3]) / zc.sum())), 2)
# the total: with effective volumes, not with real ones
assert np.isclose(E @ P, E @ ye) and not np.isclose(W @ P, W @ yw)
o("h.tot.eff", E @ ye, 1); o("h.tot.obs", W @ yw, 1); o("h.tot.prem", W @ P, 1); o("h.tot.gap", W @ P - W @ yw, 1)


# ---------- 2. Groups (regions): mean + level + noise + group ----------
def groups(ids, years, key):
    cs = cells(ids, years); A = mean_matrix(cs); n = len(A); js = sorted(ids)
    y = A @ np.array([value(c, "group") for c in cs])
    W = np.array([sum(c["volume"] for c in cs if c["cohort"] == j) for j in js])
    g = reg[[j - 1 for j in js]]; v = SIGMA2 / W; R = (g[:, None] == g).astype(float)
    C = TAU2 * np.eye(n) + GAMMA12 * R; K = C + np.diag(v)
    assert np.allclose(K, A @ cell_cov(cs, group=True) @ A.T)
    s = two_steps(y, v, g, TAU2, GAMMA12); ks = sorted(set(g))
    o(key + "mu", s["mu"]); o(key + "obs", W @ y, 1)
    assert np.isclose(W @ y, W @ s["P"])            # the whole total is right ...
    for i, k in enumerate(ks):
        m_ = g == k
        o(f"{key}k{k}.zsum", s["zk"][i], 3); o(f"{key}k{k}.y", s["yk"][i]); o(f"{key}k{k}.Z", s["Z"][i], 3)
        o(f"{key}k{k}.b", s["Z"][i] / s["Z"].sum(), 3); o(f"{key}k{k}.G", s["G"][i]); o(f"{key}k{k}.mG", s["mG"][i], 0)
        o(f"{key}k{k}.new", TAU2 + s["mG"][i], 0)
        o(f"{key}k{k}.tot.obs", W[m_] @ y[m_], 1); o(f"{key}k{k}.tot.prem", W[m_] @ s["P"][m_], 1)  # ... a region's is not
        d, m = rule(K, C, TAU2 + GAMMA12, ell=GAMMA12 * m_)
        assert np.isclose(d @ y, s["G"][i]) and np.isclose(m, TAU2 + s["mG"][i])
        dg, mg = rule(K, C, GAMMA12, ell=GAMMA12 * m_)
        assert np.isclose(dg @ y, s["G"][i]) and np.isclose(mg, s["mG"][i])
    # a rule that ignores groups: all the level variance, one collective estimate
    zi, bi = blend(v, TAU2 + GAMMA12); mui = bi @ y
    # each region on its own: best among rules unbiased whatever the region levels are
    X = np.array([g == k for k in ks], float).T
    o(key + "ign.mu", mui)
    rl, ol = [], []
    for i, j in enumerate(js):
        k = ks.index(g[i]); d, m = rule(K, C, None, i)
        assert np.isclose(d @ y, s["P"][i]) and np.isclose(m, s["m"][i])
        di = zi[i] * np.eye(n)[i] + (1 - zi[i]) * bi; mi = mse(di, K, C[:, i], C[i, i])
        z = s["z"][i]; own = z * np.eye(n)[i] + (1 - z) * np.where(g == g[i], s["z"], 0) / s["zk"][k]
        mo = mse(own, K, C[:, i], C[i, i])
        assert np.isclose(mo, TAU2 * (1 - z) + (1 - z) ** 2 * TAU2 / s["zk"][k])
        assert np.allclose(best(K, C[:, i], X, X[i])[0], own)
        for r, mr in ((di, mi), (own, mo)):          # the price is the variance of the difference of the premiums
            assert np.isclose(mr - m, (r - d) @ K @ (r - d))
        q = f"{key}p{j}."
        assert np.isclose(m, d[i] * v[i])            # the error is the own weight times the own error variance
        if n == 3:
            for a, ja in enumerate(js):
                o(f"{q}d{ja}", d[a], 3)
        o(q + "z", z, 3); o(q + "y", y[i]); o(q + "P", s["P"][i]); o(q + "m", s["m"][i], 0)
        o(q + "ign.z", zi[i], 3); o(q + "ign.P", di @ y); o(q + "ign.m", mi, 0); o(q + "ign.loss", 100 * (mi / m - 1), 1)
        o(q + "own.P", own @ y); o(q + "own.m", mo, 0); o(q + "own.loss", 100 * (mo / m - 1), 1)
        rl.append(mi / m); ol.append(mo / m)
    new = []
    for i, k in enumerate(ks):
        mi = mse(bi, K, GAMMA12 * (g == k), TAU2 + GAMMA12)
        o(f"{key}k{k}.ign.new", mi, 0); o(f"{key}k{k}.ign.loss", 100 * (mi / (TAU2 + s['mG'][i]) - 1), 1)
        new.append(mi / (TAU2 + s["mG"][i]))
    for n_, x in (("ign", rl), ("own", ol), ("new", new)):
        o(f"{key}{n_}.lo", 100 * (min(x) - 1), 1); o(f"{key}{n_}.hi", 100 * (max(x) - 1), 1)
    return s


for k_ in (1, 2):
    o(f"draw.r{k_}", next(c["group"] for c in al if c["region"] == k_)); o(f"draw.t{k_}", next(c["group2"] for c in al if c["type"] == k_))
s = groups({1, 2, 3}, {1, 2, 3, 4}, "c.")            # the corner, by hand
assert np.allclose(s["z"], [.8, .5, .2]) and np.allclose(s["Z"], [1/3, 1/5]) and np.allclose(s["Z"] / s["Z"].sum(), [5/8, 3/8])
assert np.allclose(s["m"], [207, 675, 1152]) and np.allclose(TAU2 + s["mG"], [1575, 1800])
groups(set(range(1, 11)), set(range(1, 7)), "g.")    # the whole portfolio, all six years


# ---------- 4. Crossed levels (region and type): mean + level + noise + group + group2 ----------
def crossed(ids, years, empty, key):
    cs = cells(ids, years); A = mean_matrix(cs); js = sorted(ids); n = len(js); ix = [j - 1 for j in js]
    y = A @ np.array([value(c, "group", "group2") for c in cs])
    W = np.array([sum(c["volume"] for c in cs if c["cohort"] == j) for j in js])
    r, t = reg[ix], typ[ix]; v = SIGMA2 / W
    C = TAU2 * np.eye(n) + GAMMA12 * (r[:, None] == r) + GAMMA22 * (t[:, None] == t); K = C + np.diag(v)
    assert np.allclose(K, A @ cell_cov(cs, group=True, group2=True) @ A.T)
    total = TAU2 + GAMMA12 + GAMMA22
    zi, bi = blend(v, total)
    D = np.array([rule(K, C, None, i)[0] for i in range(n)])
    assert np.isclose(W @ (D @ y), W @ y)            # result 5: any level covariances
    loss = []
    for i, j in enumerate(js):
        m = mse(D[i], K, C[:, i], C[i, i]); di = zi[i] * np.eye(n)[i] + (1 - zi[i]) * bi
        mi = mse(di, K, C[:, i], C[i, i]); q = f"{key}p{j}."
        o(q + "y", y[i]); o(q + "P", D[i] @ y); o(q + "m", m, 0); o(q + "ign.loss", 100 * (mi / m - 1), 1); loss.append(mi / m)
        if n == 3:
            for a, ja in enumerate(js):
                o(f"{q}d{ja}", D[i, a], 3)
    o(key + "ign.lo", 100 * (min(loss) - 1), 1); o(key + "ign.hi", 100 * (max(loss) - 1), 1)
    for re, ty in empty:
        assert not np.any((r == re) & (t == ty))
        ell = GAMMA12 * (r == re) + GAMMA22 * (t == ty)
        d, m = rule(K, C, total, ell=ell); mi = mse(bi, K, ell, total); q = f"{key}e{re}{ty}."
        o(q + "P", d @ y); o(q + "m", m, 0); o(q + "ign.P", bi @ y); o(q + "ign.m", mi, 0); o(q + "ign.loss", 100 * (mi / m - 1), 1)
        if n == 3:
            for a, ja in enumerate(js):
                o(f"{q}d{ja}", d[a], 3)
    return K, y


crossed({1, 2, 3}, {1, 2, 3, 4}, [(2, 2)], "x.")
crossed(set(range(1, 11)), set(range(1, 7)), [(2, 2), (3, 4)], "w.")

# the tables stay connected (regions and types linked through the cohorts)
for ids in ({1, 2, 3}, set(range(1, 11))):
    edges = [(("r", reg[j - 1]), ("t", typ[j - 1])) for j in ids]; seen = {edges[0][0]}
    for _ in edges:
        for a, b_ in edges:
            if a in seen or b_ in seen:
                seen |= {a, b_}
    assert seen == {x for e in edges for x in e}

# a full table, three regions and four types, every mean with error variance 900 (by hand in the text)
r_, t_ = np.repeat(np.arange(3), 4), np.tile(np.arange(4), 3)
Cf = TAU2 * np.eye(12) + GAMMA12 * (r_[:, None] == r_) + GAMMA22 * (t_[:, None] == t_); Kf = Cf + 900 * np.eye(12)
mf = rule(Kf, Cf, None, 0)[1]
assert np.isclose(mf, 900 / 12 * (1 + 2 * .75 + 3 * .625 + 6 * .5))
zf = 1550 / 2450; mfi = mse(zf * np.eye(12)[0] + (1 - zf) / 12, Kf, Cf[:, 0], 1550)
o("t.m", mf, 1); o("t.ign", mfi, 1); o("t.ign.loss", 100 * (mfi / mf - 1), 1)
# the bound for leaving groups out, share 1/3 of the level variance, at most n cohorts in a group (target included)
bound = lambda n, r: (2 + (n - 2) * r) ** 2 / (4 * (1 - r) * (1 + (n - 1) * r))
for n_ in (4, 5):
    o(f"g.bound{n_}", bound(n_, 1 / 3))
assert max(np.bincount(reg)) == 4

# costs: the smallest in the file, per variant; and the bound for level and noise
o("min.yearly", min(value(c, "yearly") for c in al)); o("min.group", min(value(c, "group") for c in al))
o("min.crossed", min(value(c, "group", "group2") for c in al))
o("min.bound", 200 - 60 - (SIGMA2 / .5) ** .5, 1)
assert min(c["volume"] for c in al) == .5

# ---------- The general statements on random cases (a check, not a proof) ----------
rng = np.random.default_rng(5)
for _ in range(300):
    n = int(rng.integers(2, 8)); v = rng.uniform(.1, 10, n); y = rng.normal(size=n)
    # result 5: any level covariance (of any rank), errors of the means uncorrelated: the total comes out right
    F = rng.normal(size=(n, int(rng.integers(1, n + 1)))); C = F @ F.T; K = C + np.diag(v)
    D = np.array([best(K, C[:, j])[0] for j in range(n)])
    assert np.allclose((1 / v) @ D, 1 / v)
    # ... only those volumes do it, and the error is the own weight times the own error variance, the weight in [0, 1]
    u = rng.uniform(.1, 10, n)
    assert not np.allclose(u @ D, u)
    for j in range(n):
        assert np.isclose(mse(D[j], K, C[:, j], C[j, j]), D[j, j] * v[j]) and -1e-9 <= D[j, j] <= 1 + 1e-9
    # results 3 and 4: two steps give the best rule
    g = rng.integers(0, 3, n); t2, g2 = rng.uniform(.1, 10, 2)
    C = t2 * np.eye(n) + g2 * (g[:, None] == g); K = C + np.diag(v); s = two_steps(y, v, g, t2, g2)
    for j in range(n):
        d, m = rule(K, C, None, j)
        assert np.isclose(d @ y, s["P"][j]) and np.isclose(m, s["m"][j])
        assert (d > -1e-9).all()                     # no negative weight
        # each region on its own: its price
        i = sorted(set(g)).index(g[j]); zj, zg, Zk = s["z"][j], s["zk"][i], s["Z"][i]
        own = zj * np.eye(n)[j] + (1 - zj) * np.where(g == g[j], s["z"], 0) / zg
        assert np.isclose(mse(own, K, C[:, j], C[j, j]) - m, (1 - zj) ** 2 * g2 * (1 - Zk) ** 2 * (1 / Zk - 1 / s["Z"].sum()))
        # leaving the groups out: the bound
        zi, bi = blend(v, t2 + g2); ng = max(np.bincount(g))
        assert mse(zi[j] * np.eye(n)[j] + (1 - zi[j]) * bi, K, C[:, j], C[j, j]) <= m * bound(ng, g2 / (g2 + t2)) * (1 + 1e-9)
        assert mse(bi, K, g2 * (g == g[j]), t2 + g2) <= (t2 + s["mG"][i]) * bound(ng + 1, g2 / (g2 + t2)) * (1 + 1e-9)
    for i, k in enumerate(sorted(set(g))):
        d, m = rule(K, C, t2 + g2, ell=g2 * (g == k))
        assert np.isclose(d @ y, s["G"][i]) and np.isclose(m, t2 + s["mG"][i])
    # prop:ignore (c): the cap (1 + psi)/(1 - psi), whatever the sizes of the groups
        cap = (t2 + 2 * g2) / t2
        assert mse(zi[j] * np.eye(n)[j] + (1 - zi[j]) * bi, K, C[:, j], C[j, j]) <= m * cap * (1 + 1e-9)
        assert mse(bi, K, g2 * (g == g[j]), t2 + g2) <= (t2 + s["mG"][i]) * cap * (1 + 1e-9)
    # the errors of the collective estimate, for mu and for a new cohort in a new group; a region's premiums less its cost
    d, m = rule(K, C, 0, ell=np.zeros(n)); assert np.isclose(d @ y, s["mu"]) and np.isclose(m, g2 / s["Z"].sum())
    d, m = rule(K, C, t2 + g2, ell=np.zeros(n)); assert np.isclose(d @ y, s["mu"]) and np.isclose(m, t2 + g2 + g2 / s["Z"].sum())
    for i, k in enumerate(sorted(set(g))):
        q = g == k; assert np.isclose(((s["P"] - y) / v)[q].sum(), s["zk"][i] * (1 - s["Z"][i]) * (s["mu"] - s["yk"][i]) / t2)
    # result 6: full table, equal noise: the best weights are the mean plus one factor each for row, column and cell
    a, b_ = int(rng.integers(2, 5)), int(rng.integers(2, 5)); r = np.repeat(np.arange(a), b_); t = np.tile(np.arange(b_), a)
    g1, g3, t2, v1 = rng.uniform(.1, 10, 4); N = a * b_
    C = t2 * np.eye(N) + g1 * (r[:, None] == r) + g3 * (t[:, None] == t)
    d = best(C + v1 * np.eye(N), C[:, 0])[0]
    B = np.array([np.eye(N)[0] - 1 / N, (r == 0) - 1 / a, (t == 0) - 1 / b_]).T
    assert np.allclose(B @ np.linalg.lstsq(B, d - 1 / N, rcond=None)[0], d - 1 / N)
    z1, z2, z0 = [x / (x + v1) for x in (b_ * g1 + t2, a * g3 + t2, t2)]
    R, S, E0 = (r == 0) / b_, (t == 0) / a, np.eye(N)[0]
    assert np.allclose(d, 1 / N + z1 * (R - 1 / N) + z2 * (S - 1 / N) + z0 * (E0 - R - S + 1 / N))
    assert np.isclose(mse(d, C + v1 * np.eye(N), C[:, 0], C[0, 0]), v1 / N * (1 + (a - 1) * z1 + (b_ - 1) * z2 + (a - 1) * (b_ - 1) * z0))
    # an empty cell in a 2 x 2 table: same row, same column, opposite
    s_ = t2 + v1; K = np.array([[g1 + g3 + s_, 0, g3], [0, g1 + g3 + s_, g1], [g3, g1, g1 + g3 + s_]])
    q = 4 * g1 * g3 + 4 * (g1 + g3) * s_ + 3 * s_ ** 2
    d = best(K, np.array([g1, g3, 0]))[0]
    assert np.allclose(d * q, [4 * g1 * g3 + 4 * g1 * s_ + s_ ** 2, 4 * g1 * g3 + 4 * g3 * s_ + s_ ** 2, s_ ** 2 - 4 * g1 * g3])
    # equal volumes: the largest effective volume for a given total and number of years
    T_ = int(rng.integers(1, 7)); w_ = rng.uniform(.1, 40, T_)
    assert (w_ * W0 / (w_ + W0)).sum() <= w_.sum() * W0 / (w_.sum() / T_ + W0) + 1e-9

# prop:effective for targets that are no combination of the levels: means of a history give the rule from single observations
for _ in range(100):
    n = int(rng.integers(2, 6)); c = np.repeat(np.arange(n), rng.integers(1, 5, n)); g = rng.integers(0, 3, n); vc = rng.uniform(.1, 10, len(c))
    t2, g2 = rng.uniform(.1, 10, 2); C = t2 * np.eye(n) + g2 * (g[:, None] == g); A = (c == np.arange(n)[:, None]) / vc; A = A / A.sum(1, keepdims=True)
    K = C[np.ix_(c, c)] + np.diag(vc); u = rng.uniform(-1, 1, n)       # any covariances of the target with the levels
    for ell in (np.zeros(n), g2 * (g == g[0]), u):
        assert np.allclose(best(K, ell[c])[0], best(A @ K @ A.T, ell)[0] @ A)

# ---------- Sentences of the text that a counterexample or a limit supports ----------
# prop:ignore (c) is sharp for a new cohort: groups of n and n^2 cohorts, psi = 1/3 (one mean per group is enough here)
last = 0
for n in (10, 100, 1000):
    t2, g2, v1, N = 2., 1., 1., n + n * n
    rate = t2 + g2 * ((1 - n / N) ** 2 + (n * n / N) ** 2) + (t2 + v1) / N; Z = [g2 / (g2 + (t2 + v1) / m) for m in (n, n * n)]
    ratio = rate / (t2 + g2 * (1 - Z[0]) + g2 * (1 - Z[0]) ** 2 / sum(Z)); assert last < ratio < 2; last = ratio
assert last > 1.99
# a region below the portfolio by volume-weighted means that still pays less than its cost
w = np.array([200, 1, 1, 1, 50, 5.]); y = np.array([190, 260, 260, 260, 200, 205.]); g = np.array([1, 1, 1, 1, 2, 2])
s = two_steps(y, SIGMA2 / w, g, TAU2, GAMMA12); q = g == 1
assert w[q] @ y[q] / w[q].sum() < w @ y / w.sum() and w[q] @ s["P"][q] < w[q] @ y[q]

if "--redraws" in sys.argv:
    n = 200_000; g_ = np.random.default_rng(1)
    vol = np.array([c["volume"] for c in al]); j = np.array([int(c["cohort"]) - 1 for c in al])
    cg = lambda shape, size: (g_.gamma(shape, size=size) - shape) / np.sqrt(shape)
    hit = {"yearly": 0, "group": 0, "crossed": 0}
    for _ in range(n // 10_000):
        N = 10_000
        base = 200 + 30 * cg(4, (N, J))[:, j] + np.sqrt(SIGMA2 / vol) * cg(2 * vol, (N, 60))
        gr = np.sqrt(GAMMA12) * cg(4, (N, 3))[:, reg[j] - 1]; gr2 = np.sqrt(GAMMA22) * cg(4, (N, 4))[:, typ[j] - 1]
        for k, x in (("yearly", base + np.sqrt(SIGMA02) * cg(4, (N, 60))), ("group", base + gr), ("crossed", base + gr + gr2)):
            hit[k] += int((x.min(1) < 0).sum())
    for k, h in hit.items():
        print(f"some cell negative ({k}): {100 * h / n:.3f} % of {n} redraws")
    sys.exit()

o0.save()
