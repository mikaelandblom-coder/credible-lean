"""Numbers of chapter 6: common shocks. All macros start with "q." (unique in the book).

Every premium comes from the formula the chapter states and is asserted against the linear system of chapter 2. The second half
tests the results and the general sentences of the text in random cases (a check, not a proof).
`python3 ch06.py --redraws` also counts how often a portfolio drawn from the design has a negative cost (other random numbers).
"""
import sys
import numpy as np
from common import *

o0 = Out("ch06")
OMEGAR2 = 600.0
KAPPA = SIGMA2 / TAU2


def o(key, x, nd=2):
    return o0("q." + key, x, nd)


def pct(key, x, nd=1):
    return o(key, 100 * (x - 1), nd)


al = cells(); J = 10
S = {c["year"]: c["shock"] for c in al if c["cohort"] == 1}          # the equal shock: cohort 1 has loading 1
assert all(c["loading"] == 1 for c in al if c["cohort"] == 1)


class Case:
    """Cells, the covariances without (K0) and with (K) the shock, and the rules of the chapter."""

    def __init__(self, cs, omega2=OMEGA2, loading=False, region=False):
        self.cs, self.n = cs, len(cs)
        g = lambda k: np.array([c[k] for c in cs])
        self.c, self.t, self.w, r = g("cohort"), g("year"), g("volume"), g("region")
        self.js, self.ts = sorted(set(self.c)), sorted(set(self.t)); self.T = len(self.ts)
        self.lam = g("loading") if loading else np.ones(self.n)
        self.same = (self.t[:, None] == self.t) * ((r[:, None] == r) if region else 1.)
        self.K0 = cell_cov(cs); self.Z = self.same * np.outer(self.lam, self.lam); self.at(omega2)
        self.Y = np.array([self.t == t for t in self.ts], float).T            # cells by years
        self.A = mean_matrix(cs)

    def at(self, omega2):
        self.om = omega2; self.K = self.K0 + omega2 * self.Z
        return self

    def ell(self, j):
        return TAU2 * (self.c == j)

    def best(self, j):
        return best(self.K, self.ell(j))[0]

    def ignore(self, j):
        """The classical rule, from its formula."""
        W = np.array([self.w[self.c == i].sum() for i in self.js]); z = W / (W + KAPPA); i = self.js.index(j)
        d = (z[i] * np.eye(len(W))[i] + (1 - z[i]) * z / z.sum()) @ self.A
        assert np.allclose(d, best(self.K0, self.ell(j))[0])
        return d

    def out(self, j):
        """The year taken out: one free mean for each year, at the average year (thm:yearout)."""
        d = best(self.K0, self.ell(j), self.Y, np.full(self.T, 1 / self.T))[0]
        # the same from the year figures: the plain average of them, plus z_j times the own mean of what is left
        V = np.linalg.inv(self.K0); B = np.linalg.solve(self.Y.T @ V @ self.Y, self.Y.T @ V)
        own = self.w * (self.c == j) / self.w[self.c == j].sum(); W = self.w[self.c == j].sum()
        assert np.allclose(d, B.mean(0) + W / (W + KAPPA) * (own - own @ self.Y @ B)); self.figures = B
        R = np.array([(self.w * (self.c == i) / self.w[self.c == i].sum()) @ (np.eye(self.n) - self.Y @ B) for i in self.c])     # cor:yearfigures
        part = np.eye(self.n) - (np.array([self.w[self.c == i].sum() for i in self.c]) ** -1 * KAPPA + 1)[:, None] ** -1 * R
        assert np.allclose(B, (self.Y * self.w[:, None]).T @ part / (self.Y.T @ self.w)[:, None])
        return d

    def means(self, j):
        i = self.js.index(j)
        return best(self.A @ self.K @ self.A.T, TAU2 * np.eye(len(self.js))[i])[0] @ self.A

    def err(self, d, j, shock=True):
        return mse(d, self.K if shock else self.K0, self.ell(j))

    def totals(self, d):
        return self.Y.T @ d

    def border(self, j):
        d, f = self.ignore(j), self.out(j); p = self.totals(d)
        return (self.err(f, j, False) - self.err(d, j, False)) / (p @ p - 1 / self.T)


def equal_costs(cs):
    return np.array([c["mean"] + c["level"] + c["noise"] + S[c["year"]] for c in cs])


# ---------- 1. The same shock for all: the corner ----------
cs = cells({1, 2, 3}, {1, 2, 3, 4}); C = Case(cs); y = equal_costs(cs)
for c, v in zip(cs, y):
    o(f"c.y{c['cohort']:.0f}{c['year']:.0f}", v)
for t in range(4):
    o(f"c.s{t+1}", S[t + 1])
own = C.A @ y
for j in (1, 2, 3):
    b, i, f = C.best(j), C.ignore(j), C.out(j); pi = C.totals(i); pb = C.totals(b)
    assert np.allclose(C.totals(f), 1 / 4)
    k = f"c.p{j}."; m = C.err(b, j); o(k + "y", own[j - 1])
    for n_, d in (("b", b), ("i", i), ("f", f)):
        o(k + n_ + "P", d @ y); o(k + n_ + "m", C.err(d, j), 1); pct(k + n_ + "l", C.err(d, j) / m, 2)
        o(k + n_ + "0", C.err(d, j, False), 1)
        assert np.isclose(C.err(d, j), C.err(d, j, False) + OMEGA2 * (C.totals(d) ** 2).sum())
        for t in range(4):
            o(f"{k}{n_}t{t+1}", C.totals(d)[t], 3)
    o(k + "border", C.border(j), 0); o(k + "sq", pi @ pi, 4); o(k + "bound", OMEGA2 * (pi @ pi - 1 / 4), 2)
for t in range(4):
    o(f"c.b{t+1}", (C.figures @ y)[t])
o("c.bm", (C.figures @ y).mean())
V = np.array([[c["volume"] for c in cs if c["cohort"] == j] for j in (1, 2, 3)]); U = y.reshape(3, 4); share = V / V.sum(1, keepdims=True); zz = V.sum(1) / (V.sum(1) + KAPPA)
beta = (V * U).sum(0) / V.sum(0); rounds = 0                 # cor:yearfigures by repetition, starting from the yearly averages
for t in range(4):
    o(f"c.a{t+1}", beta[t])
while True:
    r = (share * (U - beta)).sum(1); new = (V * (U - (zz * r)[:, None])).sum(0) / V.sum(0); rounds += 1
    if rounds == 1:
        for k in range(4):
            o(f"c.a{k+1}new", new[k])
        for j in range(3):
            o(f"c.r{j+1}new", r[j])
    step = abs(new - beta).max(); beta = new
    if step < .001: break
r = (share * (U - beta)).sum(1); o("c.rounds", rounds, 0); assert all(f"{beta.mean() + zz[j] * r[j]:.1f}" == f"{C.out(j + 1) @ y:.1f}" for j in range(3)); print("error left", abs(beta - C.figures @ y).max())
i2 = C.ignore(2); assert np.isclose(C.err(i2, 2, False), 600) and np.allclose(C.totals(i2), [.2, .24, 19 / 75, 23 / 75])
own2 = C.w * (C.c == 2) / 10; B = C.figures; o("c.r2", own2 @ (y - C.Y @ B @ y)); assert np.isclose(C.out(2) @ y, (B @ y).mean() + .5 * (own2 @ (y - C.Y @ B @ y)))

# ---------- the whole portfolio, and cohort 1 with a short history ----------
P = Case(al); bd = []
losses = {k: [] for k in "ifm"}; under = []
for j in range(1, 11):
    b, i, f, a = P.best(j), P.ignore(j), P.out(j), P.means(j); m = P.err(b, j); k = f"g.p{j}."
    o(k + "b", m, 1); o(k + "said", P.err(i, j, False), 1); o(k + "i", P.err(i, j), 1); under.append(P.err(i, j) / P.err(i, j, False))
    for n_, d in (("i", i), ("f", f), ("m", a)):
        pct(k + n_ + "l", P.err(d, j) / m, 2); losses[n_].append(P.err(d, j) / m)
    bd.append(P.border(j)); o(k + "border", bd[-1], 0)
for n_ in "ifm":
    pct(f"g.{n_}.lo", min(losses[n_]), 2); pct(f"g.{n_}.hi", max(losses[n_]), 2)
o("g.bd.lo", min(bd), 0); o("g.bd.hi", max(bd), 0); o("g.under", max(under), 2)
o("g.floor", OMEGA2 / 6, 1); yv = [SIGMA2 / P.w[P.t == t].sum() for t in P.ts]; o("g.yv.lo", min(yv), 0); o("g.yv.hi", max(yv), 0)
assert np.allclose(under[3], P.err(P.ignore(4), 4) / P.err(P.ignore(4), 4, False)) and max(under) == under[3]
a4 = [P.err(P.best(4), 4)]
hs = [c for c in al if c["first"] <= c["year"] <= c["last"]]; H = Case(hs)
b, i, f = H.best(1), H.ignore(1), H.out(1)
for n_, d in (("b", b), ("i", i), ("f", f)):
    o(f"h.{n_}m", H.err(d, 1), 1); o(f"h.{n_}0", H.err(d, 1, False), 1); pct(f"h.{n_}l", H.err(d, 1) / H.err(b, 1)); o(f"h.{n_}s", OMEGA2 * (H.totals(d) ** 2).sum(), 1)
    for t in range(6):
        o(f"h.{n_}t{t+1}", H.totals(d)[t], 3)
    o(f"h.{n_}own", d[H.c == 1].sum(), 3)
o("h.border", H.border(1), 0); pct("h.ml", H.err(H.means(1), 1) / H.err(b, 1)); hv = [SIGMA2 / H.w[H.t == t].sum() for t in H.ts]; o("h.yv.lo", min(hv), 0); o("h.yv.hi", max(hv), 0)
hb = [H.border(j) for j in range(1, 11)]; o("h.bd.lo", min(hb), 0); o("h.bd.hi", max(hb), 0); pi = H.totals(i); o("h.bound", OMEGA2 * (pi @ pi - 1 / 6), 1)
o("h.six", P.err(P.best(1), 1), 1)
oth = [H.err(H.ignore(j), j) / H.err(H.best(j), j) for j in range(2, 11)]; pct("h.others", max(oth), 2)
# the figure: losses of the two rules for cohort 1 as the shock grows
curve = {"i": [], "f": []}
for x in range(0, 801, 25):
    H.at(x); m = H.err(H.best(1), 1)
    for n_, d in (("i", i), ("f", f)):
        curve[n_].append(f"({x},{100 * (H.err(d, 1) / m - 1):.3f})")
for n_ in curve:
    o("fig." + n_, " ".join(curve[n_]))
H.at(H.border(1)); o("fig.bx", H.om, 1); o("fig.by", 100 * (H.err(i, 1) / H.err(H.best(1), 1) - 1), 3); H.at(OMEGA2)


# ---------- other sizes of the shock; loadings ----------
L = Case(al, loading=True)


def remove(C, j):
    """The best rule that no shock can reach: total loading zero in every year."""
    X = np.column_stack([np.ones(C.n), C.Y * C.lam[:, None]])
    return best(C.K0, C.ell(j), X, np.eye(C.T + 1)[0])[0]


for om in (100, 400, 1600, 6400):
    P.at(om); H.at(om); L.at(om)
    rows = {"ei": [], "ef": [], "li": [], "lf": [], "lr": []}
    for j in range(1, 11):
        m, ml = P.err(P.best(j), j), L.err(L.best(j), j); i, f, r = P.ignore(j), P.out(j), remove(L, j)
        assert np.isclose(L.err(r, j), L.err(r, j, False))
        for k, x in (("ei", P.err(i, j) / m), ("ef", P.err(f, j) / m), ("li", L.err(i, j) / ml), ("lf", L.err(f, j) / ml), ("lr", L.err(r, j) / ml)):
            rows[k].append(x)
    for k, x in rows.items():
        pct(f"s{om}.{k}.lo", min(x), 0 if k == "lr" else 1 if k[0] == "l" else 2); pct(f"s{om}.{k}.hi", max(x), 0 if k == "lr" else 1)
    assert {bool(L.err(remove(L, j), j) < L.err(L.ignore(j), j)) for j in range(1, 11)} == {om == 6400}   # for every cohort, or for none
    m = H.err(H.best(1), 1); pct(f"s{om}.hi1", H.err(H.ignore(1), 1) / m); pct(f"s{om}.hf1", H.err(H.out(1), 1) / m)
P.at(OMEGA2); H.at(OMEGA2); L.at(OMEGA2)
for j in range(1, 11):
    b, i, f, r = L.best(j), L.ignore(j), L.out(j), remove(L, j); m = L.err(b, j); k = f"l.p{j}."
    o(k + "lam", f"{al[6 * (j - 1)]['loading']:g}"); o(k + "b", m, 1); o(k + "said", L.err(i, j, False), 1)
    for n_, d in (("i", i), ("f", f)):
        pct(k + n_ + "l", L.err(d, j) / m, 1)
    pct(k + "rl", L.err(r, j) / m, 0); pct(k + "ml", L.err(L.means(j), j) / m, 1)
    hit = lambda d: (L.Y.T @ (L.lam * d))
    o(k + "hit", np.sqrt(OMEGA2 * (hit(b) ** 2).sum()), 1); o(k + "hiti", np.sqrt(OMEGA2 * (hit(i) ** 2).sum()), 1)
for om in (400, 6400):                                   # the best rule for an equal shock, used although the loadings differ
    P.at(om); L.at(om); x = [L.err(P.best(j), j) / L.err(L.best(j), j) for j in range(1, 11)]; pct(f"l.e{om}.lo", min(x)); pct(f"l.e{om}.hi", max(x))
P.at(OMEGA2); L.at(OMEGA2)
best4 = L.best(4); o("l.b4.s", OMEGA2 * ((L.Y.T @ (L.lam * best4)) ** 2).sum(), 1); assert OMEGA2 * ((L.Y.T @ (L.lam * best4)) ** 2).sum() < 400 / 6
o("l.w4.half", best4[(L.lam == .5)].sum(), 3); o("l.w4.halfi", L.ignore(4)[(L.lam == .5)].sum(), 3)


# ---------- a shock in one region ----------
def region_rule(y, v, g, c, t2, g2=None):
    """thm:regionshock on means: v error variances with the shock, c[k] the error covariance within region k.
    With g2[k], a region level of that variance as well (cor:both)."""
    ks = sorted(set(g)); c = np.array([c[k] for k in ks]); i = np.array([ks.index(k) for k in g]); g2 = np.zeros(len(ks)) if g2 is None else np.array([g2[k] for k in ks])
    tot = c + g2; z = t2 / (t2 + v - c[i]); zk = np.array([z[i == k].sum() for k in range(len(ks))])
    M = np.array([np.where(i == k, z, 0) / zk[k] for k in range(len(ks))])          # region means as weights
    Sk = tot + t2 / zk; Z = tot / Sk; V = 1 / (1 / Sk).sum(); mu = V * (1 / Sk) @ M
    G = Z[:, None] * M + (1 - Z)[:, None] * mu; I = np.eye(len(v))
    D = np.array([mu + z[q] * (I[q] - G[i[q]]) + (g2[i[q]] / tot[i[q]] if tot[i[q]] else 0) * (G[i[q]] - mu) for q in range(len(v))])
    e = t2 * (1 - z) + z ** 2 * tot[i] * (1 - Z[i]) + V * (1 - z * (1 - Z[i])) ** 2
    return dict(z=z, zk=zk, S=Sk, Z=Z, V=V, mu=mu, M=M, G=G, D=D, m=e)


R = Case(cs, omega2=OMEGAR2, region=True); yr = np.array([c["mean"] + c["level"] + c["noise"] + c["rshock"] for c in cs]); ybar = R.A @ yr
for c, v in zip(cs, yr):
    o(f"r.y{c['cohort']:.0f}{c['year']:.0f}", v)
Kb = R.A @ R.K @ R.A.T; v = np.diag(Kb) - TAU2; g = np.array([1, 2, 1]); assert np.isclose(Kb[0, 2], 156) and Kb[0, 1] == Kb[1, 2] == 0
s = region_rule(ybar, v, g, {1: 156., 2: 0.}, TAU2); lev = region_rule(ybar, v - np.array([156, 0, 156]), g, {1: 0., 2: 0.}, TAU2, {1: 156., 2: 0.})
s2 = region_rule(ybar, v, g, {1: 156., 2: 153.}, TAU2); assert np.allclose(s["D"], s2["D"]) and np.allclose(s["m"], s2["m"])     # a cohort alone: c_k is free
plain = np.array([900 / (900 + 225), .5, .2]); pl = plain[:, None] * np.eye(3) + (1 - plain)[:, None] * plain / plain.sum()
for j in range(3):
    k = f"r.p{j+1}."; l = TAU2 * np.eye(3)[j]; d, _ = best(Kb, l); assert np.allclose(d, s["D"][j]) and np.isclose(mse(d, Kb, l), s["m"][j])
    ll = l + 156. * (g == g[j]) * (g == 1); dl, _ = best(Kb, ll); assert np.allclose(dl, lev["D"][j])
    o(k + "y", ybar[j]); o(k + "v", v[j], 2); o(k + "z", s["z"][j], 3); o(k + "P", d @ ybar); o(k + "m", s["m"][j], 0); o(k + "lP", dl @ ybar)
    o(k + "lm", mse(dl, Kb, ll, TAU2 + 156 * (g[j] == 1)), 0); o(k + "iP", pl[j] @ ybar); o(k + "im", mse(pl[j], Kb, l), 0)
    pct(k + "il", mse(pl[j], Kb, l) / s["m"][j], 2)
    for a in range(3):
        o(f"{k}d{a+1}", d[a], 3); o(f"{k}l{a+1}", dl[a], 3); o(f"{k}i{a+1}", pl[j][a], 3)
    cb = R.err(R.best(j + 1), j + 1); o(k + "cell", cb, 1); o(k + "mm", s["m"][j], 1)
for k in (0, 1):
    o(f"r.k{k+1}.y", s["M"][k] @ ybar); o(f"r.k{k+1}.Z", s["Z"][k], 3); o(f"r.k{k+1}.G", s["G"][k] @ ybar); o(f"r.k{k+1}.S", s["S"][k], 1); o(f"r.k{k+1}.zs", s["zk"][k], 3)
    o(f"r.k{k+1}.w", s["V"] / s["S"][k], 3)
o("r.mu", s["mu"] @ ybar); o("r.one", 1 - s["Z"][0], 3); o("r.gap", (s["G"][0] - s["mu"]) @ ybar); assert np.allclose(lev["D"][2] - s["D"][2], s["G"][0] - s["mu"])
# the whole portfolio, by the system; and the recipe with an average covariance in each region
Q = Case(al, omega2=OMEGAR2, region=True); Kq = Q.A @ Q.K @ Q.A.T; gq = np.array([al[6 * j]["region"] for j in range(10)]).astype(int)
cov = {k: Kq[np.ix_(gq == k, gq == k)][~np.eye((gq == k).sum(), dtype=bool)] for k in (1, 2, 3)}
o("rg.c.lo", min(x.min() for x in cov.values()), 0); o("rg.c.hi", max(x.max() for x in cov.values()), 0)
rr = region_rule(np.zeros(10), np.diag(Kq) - TAU2, gq, {k: x.mean() for k, x in cov.items()}, TAU2); ls = {k: [] for k in "ifmr"}
for j in range(1, 11):
    m = Q.err(Q.best(j), j); k = f"rg.p{j}."; o(k + "b", m, 1)
    for n_, d in (("i", Q.ignore(j)), ("f", Q.out(j)), ("m", Q.means(j)), ("r", rr["D"][j - 1] @ Q.A)):
        pct(k + n_ + "l", Q.err(d, j) / m, 1); ls[n_].append(Q.err(d, j) / m)
for n_ in ls:
    pct(f"rg.{n_}.lo", min(ls[n_]), 1); pct(f"rg.{n_}.hi", max(ls[n_]), 1)
assert min(equal_costs(al)) > 0 and min(c["mean"] + c["level"] + c["noise"] + c["rshock"] for c in al) > 0

# the example after thm:yearout: a year with almost no volume makes taking the year out dear
few = [dict(cohort=j, year=t, volume=w, region=1, loading=1) for j in (1, 2) for t, w in ((1, 10.), (2, 10.), (3, .05))]
F = Case(few, omega2=100.)
for n_, d in (("b", F.best(1)), ("i", F.ignore(1)), ("f", F.out(1))):
    o(f"thin.{n_}", F.err(d, 1), 0)

# ex:unlinked: two cohorts, each seen in a year of its own; the border is tau^2 + sigma^2/w
for w in (.1, 1000., 10.):
    U_ = Case([dict(cohort=j, year=j, volume=w, region=1, loading=1) for j in (1, 2)]); assert np.isclose(U_.border(1), TAU2 + SIGMA2 / w)
U_ = Case([dict(cohort=j, year=j, volume=1000., region=1, loading=1) for j in (1, 2)])
for n_, d in (("b", U_.best(1)), ("i", U_.ignore(1)), ("f", U_.out(1))):
    o(f"un.{n_}", U_.err(d, 1), 0)
o("un.border", U_.border(1), 0); o("un.v", SIGMA2 / 1000, 0)

# ---------- The results and the general sentences on random cases (a check, not a proof) ----------
rng = np.random.default_rng(6)


def history():
    """Cohorts with gaps, some with one year only, and very uneven volumes."""
    n, T = int(rng.integers(2, 6)), int(rng.integers(2, 7)); cells_ = []
    for j in range(n):
        years = rng.choice(T, 1 if rng.random() < .3 else int(rng.integers(1, T + 1)), replace=False)
        cells_ += [(j, t, 10 ** rng.uniform(-2, 2)) for t in years]
    return [np.array(x) for x in zip(*cells_)]


for case in range(600):
    c, t, w = history(); n = len(c); same = lambda a: (a[:, None] == a).astype(float)
    t2, s2_, om = 10 ** rng.uniform(-1, 1, 3); K0 = t2 * same(c) + np.diag(s2_ / w)
    if case % 3 == 1:                                     # any covariances without the shock will do: a yearly part and groups
        K0 += rng.uniform(0, 3) * np.eye(n) + rng.uniform(0, 3) * same(c % 2)
    ell = t2 * (c == c[0]); v0 = t2; ts = np.unique(t); T = len(ts); Y = (t[:, None] == ts).astype(float); Sh = Y @ Y.T; K = K0 + om * Sh
    E = lambda d, om_=om: mse(d, K0 + om_ * Sh, ell, v0)
    d0, db, df = best(K0, ell)[0], best(K, ell)[0], best(K0, ell, Y, np.ones(T) / T)[0]
    d = rng.normal(size=n); d += (1 - d.sum()) / n; p = Y.T @ d; tol = 1e-7 * (1 + E(d))
    assert abs(E(d) - E(d, 0) - om * p @ p) < tol and p @ p >= 1 / T - 1e-12 and E(d) >= om / T                       # thm:yeartotals
    p0 = Y.T @ d0; h = p0 @ p0 - 1 / T; price = E(d0) - E(db); big = 1e-7 * (1 + E(df))
    assert -big < price <= om * h + big and np.isclose(h, ((p0 - 1 / T) ** 2).sum())                                     # thm:shockfree (b)
    assert np.allclose(d0, db, atol=1e-6) == np.allclose(p0, 1 / T, atol=1e-6)                                         # (a), this way or that
    assert np.allclose(Y.T @ df, 1 / T) and np.allclose(df, best(K, ell, Y, np.ones(T) / T)[0], atol=1e-6)               # thm:yearout (a)
    gap = E(df, 0) - E(d0, 0); assert -big < E(df) - E(db) <= gap + big                                               # (c)
    last0, lastf = -1., np.inf
    grid = (0, .1, 1, 10); pr = []
    for x in grid:
        bx = E(best(K0 + x * Sh, ell)[0], x); a, b_ = E(d0, x) - bx, E(df, x) - bx
        assert a >= last0 - big and b_ <= lastf + big; last0, lastf = a, b_; pr.append((a, b_))                          # ignoring ever dearer, taking out ever cheaper
    far = 1e6 * (1 + E(df, 0)); assert np.allclose(best(K0 + far * Sh, ell)[0], df, atol=1e-2)
    if h > 1e-6:                                          # cor:border
        for x in (.9, 1.1):
            assert (E(d0, x * gap / h) < E(df, x * gap / h)) == (x < 1)

# ignoring is free when every cohort is seen every year with a volume of its own that does not change
for _ in range(100):
    n, T = int(rng.integers(2, 6)), int(rng.integers(1, 6)); c, t = np.repeat(np.arange(n), T), np.tile(np.arange(T), n); w = np.repeat(10 ** rng.uniform(-2, 2, n), T)
    K0 = (c[:, None] == c) + np.diag(5 / w); K = K0 + 7. * (t[:, None] == t); assert np.allclose(best(K0, 1. * (c == 0))[0], best(K, 1. * (c == 0))[0], atol=1e-7)

# thm:growth, and what the text says about the total and the border
for _ in range(300):
    n, T = int(rng.integers(2, 6)), int(rng.integers(2, 7)); Wj = 10 ** rng.uniform(-1, 2, n); u = 10 ** rng.uniform(-1, 1, T); u /= u.sum(); W = Wj.sum()
    c, t = np.repeat(np.arange(n), T), np.tile(np.arange(T), n); w = Wj[c] * u[t]; t2, s2_, om = 10 ** rng.uniform(-1, 1, 3)
    K0 = t2 * (c[:, None] == c) + np.diag(s2_ / w); K = K0 + om * (t[:, None] == t); Y = (t[:, None] == np.arange(T)).astype(float)
    p = 1 / (om + s2_ / (W * u)); q = np.argsort(u); assert (np.diff(p[q]) >= -1e-12).all() and (np.diff((p / u)[q]) <= 1e-9 * (p / u).max()).all()   # less uneven than u
    hm = 1 / p.sum(); p *= hm; z = Wj / (Wj + s2_ / t2); D = []
    for j in range(n):
        ell = t2 * (c == j); d0 = best(K0, ell)[0]; db = best(K, ell)[0]; avg = Wj[c] / W; df = best(K0, ell, Y, np.ones(T) / T)[0]
        assert np.allclose(db, d0 + avg * (p - u)[t], atol=1e-7) and np.allclose(df, d0 + avg * (1 / T - u)[t], atol=1e-7) and np.allclose(Y.T @ d0, u)
        m0 = t2 * (1 - z[j]) + t2 * (1 - z[j]) ** 2 / z.sum(); D.append(db)
        assert np.isclose(mse(db, K, ell, t2), m0 + hm - s2_ / W) and np.isclose(mse(d0, K, ell, t2), m0 + om * u @ u)
        assert np.isclose(mse(df, K, ell, t2), m0 + om / T + s2_ / W * ((1 / (T * T * u)).sum() - 1))
        border = s2_ / W * ((1 / (T * T * u)).sum() - 1) / (u @ u - 1 / T); e = (u - 1 / T) ** 2
        assert np.isclose(border, (e * s2_ / (W * u)).sum() / e.sum()) and s2_ / (W * u.max()) <= border * (1 + 1e-9) and border <= s2_ / (W * u.min()) * (1 + 1e-9)
    y = rng.normal(size=len(c)); year = np.array([(w * y)[t == q].sum() / w[t == q].sum() for q in range(T)])
    assert np.isclose(sum(Wj[j] * D[j] @ y for j in range(n)), (w * y).sum() + W * (p - u) @ year)

# prop:loadings
for _ in range(200):
    c, t, w = history(); lam = rng.choice([0, .5, 1., 1.5], c.max() + 1) if rng.random() < .5 else np.full(c.max() + 1, 1.5); l = lam[c]; n = len(c)
    ts = np.unique(t); Y = (t[:, None] == ts).astype(float); X = np.column_stack([np.ones(n), Y * l[:, None]]); x0 = np.eye(len(ts) + 1)[0]
    can = np.linalg.matrix_rank(np.column_stack([X.T, x0])) == np.linalg.matrix_rank(X.T)
    assert can == any((l[t == q] == 0).any() or len(set(l[t == q])) > 1 for q in ts)
    K0 = (c[:, None] == c) + np.diag(3 / w); d = rng.normal(size=n); d += (1 - d.sum()) / n; q = Y.T @ (l * d)
    assert np.isclose(mse(d, K0 + 2 * np.outer(l, l) * (t[:, None] == t), 1. * (c == 0), 1), mse(d, K0, 1. * (c == 0), 1) + 2 * q @ q)

# thm:regionshock and cor:both, with v_j below c_k allowed as long as tau^2 + v_j > c_k
for _ in range(500):
    n = int(rng.integers(2, 9)); g = rng.integers(0, 4, n); ck = {k: float(rng.choice([0, 1]) * rng.uniform(.1, 6)) for k in range(4)}; gk = {k: float(rng.choice([0, 1]) * rng.uniform(.1, 6)) for k in range(4)}
    t2 = rng.uniform(.1, 5); cj = np.array([ck[k] for k in g]); v = np.maximum(cj + rng.uniform(-.5, 6, n) * np.minimum(t2, 1), .01)
    if (t2 + v <= cj + .02).any(): continue
    K = t2 * np.eye(n) + np.diag(v - cj) + np.where(g[:, None] == g, cj, 0)
    if np.linalg.eigvalsh(K)[0] < 1e-6: continue
    s = region_rule(None, v, g, ck, t2); K2 = K + np.where(g[:, None] == g, np.array([gk[k] for k in g]), 0); b_ = region_rule(None, v, g, ck, t2, gk)
    for j in range(n):
        l = t2 * np.eye(n)[j]; d = best(K, l)[0]; assert np.allclose(d, s["D"][j]) and np.isclose(mse(d, K, l, t2), s["m"][j])
        assert np.allclose(best(K2, l + gk[g[j]] * (g == g[j]))[0], b_["D"][j])
# prop:multiply: exact moments of a small example, every outcome listed
mu, ta, w_ = 7., 2., .3; E_ = lambda f: np.mean([f(*x) for x in np.array(np.meshgrid(*[[-1, 1]] * 4)).T.reshape(-1, 4)])
Yf = lambda a, s: (mu + ta * a) * (1 + w_ * s)
cv = lambda f, h: E_(lambda *x: f(*x) * h(*x)) - E_(f) * E_(h)
Y11, Y12, Y21, Y22 = (lambda a, b, s, r: Yf(a, s)), (lambda a, b, s, r: Yf(a, r)), (lambda a, b, s, r: Yf(b, s)), (lambda a, b, s, r: Yf(b, r))
assert np.allclose([cv(Y11, Y11), cv(Y11, Y12), cv(Y11, Y21), cv(Y11, Y22), cv(Y11, lambda a, b, s, r: mu + ta * a)], [ta**2 + (mu**2 + ta**2) * w_**2, ta**2, mu**2 * w_**2, 0, ta**2])
# prop:shockmeans: means lose nothing for every cohort iff the cohorts that are hit have equal volumes over the years
for case in range(200):
    n, T = int(rng.integers(2, 5)), int(rng.integers(2, 5)); c, t = np.repeat(np.arange(n), T), np.tile(np.arange(T), n); lam = rng.choice([0, 1, .5], n)
    flat = rng.random(n) < (1 if case % 2 else .5); w = np.where(flat[c], 2. + c, 10 ** rng.uniform(-1, 1, n * T)); K = (c[:, None] == c) + np.diag(3 / w) + 4 * np.outer(lam[c], lam[c]) * (t[:, None] == t)
    A = (c == np.arange(n)[:, None]) * w; A = A / A.sum(1, keepdims=True)
    free = all(np.allclose(best(K, 1. * (c == j))[0], best(A @ K @ A.T, np.eye(n)[j])[0] @ A, atol=1e-7) for j in range(n))
    assert free == all(flat[j] or lam[j] == 0 for j in range(n))

if "--redraws" in sys.argv:
    N, reps = 10_000, 20; g_ = np.random.default_rng(2); idx = lambda k: np.array([int(c[k]) - 1 for c in al]); j, t, r = idx("cohort"), idx("year"), idx("region")
    vol, lam = np.array([c["volume"] for c in al]), np.array([c["loading"] for c in al]); cg = lambda k, size: (g_.gamma(k, size=size) - k) / np.sqrt(k); hit = dict(equal=0, loadings=0, region=0)
    for _ in range(reps):
        base = 200 + 30 * cg(4, (N, 10))[:, j] + np.sqrt(SIGMA2 / vol) * cg(2 * vol, (N, 60)); s = 20 * cg(4, (N, 6))[:, t]; R_ = np.sqrt(OMEGAR2) * cg(4, (N, 3, 6))[:, r, t]
        for k, x in (("equal", base + s), ("loadings", base + lam * s), ("region", base + R_)):
            hit[k] += int((x.min(1) < 0).sum())
    for k, h in hit.items():
        print(f"some cell negative ({k}): {100 * h / (N * reps):.3f} % of {N * reps} redraws")
    sys.exit()

o0.save()
