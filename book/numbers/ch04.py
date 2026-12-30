"""Numbers of chapter 4. Data: the corner (cohorts 1 to 3, years 1 to 4), and the design of the whole portfolio."""
import numpy as np
from common import *

o = Out("ch04")
W = np.array([40, 10, 2.5]); I3 = np.eye(3); K0 = np.diag([1125, 1800, 4500.0]); v0 = 9000 / W
cs = cells({1, 2, 3}, {1, 2, 3, 4}); A = mean_matrix(cs)
y = A @ np.array([c["mean"] + c["level"] + c["noise"] for c in cs])
ys = A @ np.array([c["mean"] + c["level"] + c["noise"] + c["shock"] for c in cs])


def line(K, ell, own, avg):
    """Best z on z*own + (1-z)*avg, and the variance of own - avg."""
    h = own - avg; V = h @ K @ h
    return h @ (ell - K @ avg) / V, V


# Staircase for cohort 2, no shock, by hand
m = W / W.sum(); e2 = I3[1]; l2 = 900 * e2
z, V = line(K0, l2, e2, m); o("V", V, 1); o("z", z, 3); o("cov", 900 * m[1], 1); o("num", 900 - 900 * m[1], 1)
top = z * e2 + (1 - z) * m; o("line", mse(top, K0, l2), 1); o("line.price", mse(top, K0, l2) - 600, 1)
half = .5 * e2 + .5 * m; o("half", mse(half, K0, l2), 1); o("half.price", (z - .5) ** 2 * V, 1)
assert np.isclose(mse(half, K0, l2), mse(top, K0, l2) + (z - .5) ** 2 * V)
o("half.total", mse(half, K0, l2) - 600, 1)
o("st.own.price", (1 - z) ** 2 * V, 1); o("st.avg.mse", mse(m, K0, l2), 1); o("st.avg.price", z ** 2 * V, 1)
best2 = np.array([4, 10, 1]) / 15
for k, d in (("best", best2), ("line", top), ("half", half), ("own", e2), ("avg", m)): o(f"P.{k}", d @ y)
o("P.known", 100 + .5 * y[1]); o("st.vol", m @ y)

# The whole portfolio with the shock: exact mean squared errors from the design
al = cells(); Aa = mean_matrix(al); Kc = cell_cov(al, shock=True); Km = Aa @ Kc @ Aa.T; J = 10; I = np.eye(J)
Wa = np.array([sum(c["volume"] for c in al if c["cohort"] == j + 1) for j in range(J)])
lam = [next(c["loading"] for c in al if c["cohort"] == j + 1) for j in range(J)]
za = Wa / (Wa + 10); b = za / za.sum()
o("zsum", za.sum(), 3); BC = []
for j in range(J):
    lc = np.array([900.0 * (c["cohort"] == j + 1) for c in al]); lm = 900 * I[j]
    a0 = mse(best(Kc, lc)[0], Kc, lc); a1 = mse(best(Km, lm)[0], Km, lm)
    zz, Vz = line(Km, lm, I[j], b); a2 = mse(zz * I[j] + (1 - zz) * b, Km, lm)
    a3 = mse(za[j] * I[j] + (1 - za[j]) * b, Km, lm)
    assert np.isclose(a3 - a2, (zz - za[j]) ** 2 * Vz) and a0 <= a1 + 1e-9 <= a2 + 2e-9 <= a3 + 3e-9
    k = f"p{j+1}."; BC.append(a0)
    o(k + "w", f"{Wa[j]:g}"); o(k + "l", f"{lam[j]:g}"); o(k + "z", za[j], 2); o(k + "zz", zz, 2)
    for n, x in (("c", a0), ("m", a1), ("b", a2), ("f", a3), ("o", mse(I[j], Km, lm)), ("a", mse(b, Km, lm))): o(k + n, x, 1)
    o(k + "loss", 100 * (a3 / a0 - 1), 1)
S = Km - 900 * I; s = np.sqrt(np.diag(S)); ev = np.linalg.eigvalsh(S / np.outer(s, s))
o("ev0", ev[0], 3); o("ev1", ev[-1], 3); o("evbound", (ev[0] + ev[-1]) ** 2 / (4 * ev[0] * ev[-1]), 3)
zr = 900 / (900 + s ** 2); br = zr / zr.sum(); worst = 0
for j in range(J):
    r = mse(zr[j] * I[j] + (1 - zr[j]) * br, Km, 900 * I[j]) / mse(best(Km, 900 * I[j])[0], Km, 900 * I[j]); worst = max(worst, r)
o("evworst", worst, 3)
rat = [mse(zr[j] * I[j] + (1 - zr[j]) * br, Km, 900 * I[j]) / (900 * (1 - zr[j]) * (1 + (1 - zr[j]) / zr.sum())) for j in range(J)]
cl = [mse(za[j] * I[j] + (1 - za[j]) * b, Km, 900 * I[j]) for j in range(J)]
bm = [mse(best(Km, 900 * I[j])[0], Km, 900 * I[j]) for j in range(J)]
o("clworst", max(x / y for x, y in zip(cl, bm)), 3)
sr = [cl[j] / (900 * (1 - za[j]) * (1 + (1 - za[j]) / za.sum())) for j in range(J)]
o("cl.lo", min(sr), 2); o("cl.hi", max(sr), 2)
own = [mse(I[j], Km, 900 * I[j]) / BC[j] for j in range(J)]; col = [mse(b, Km, 900 * I[j]) / BC[j] for j in range(J)]
for n, x in (("own.lo", min(own)), ("own.hi", max(own)), ("col.lo", min(col)), ("col.hi", max(col))): o("w." + n, 100 * (x - 1), 0)
o("st.lo", min(rat), 3); o("st.hi", max(rat), 3)

# Strong equal correlation
v = np.array([.25, 1, 4]); R = np.full((3, 3), .8) + .2 * I3; Kr = I3 + R * np.sqrt(np.outer(v, v))
zr = 1 / (1 + v); br = zr / zr.sum(); mu, _ = best(Kr, np.zeros(3))
for j in range(3):
    b0 = mse(best(Kr, I3[j])[0], Kr, I3[j], 1); zz, _ = line(Kr, I3[j], I3[j], mu)
    o(f"st{j+1}.best", b0, 3); o(f"st{j+1}.blend", mse(zz * I3[j] + (1 - zz) * mu, Kr, I3[j], 1), 3)
    o(f"st{j+1}.bs", mse(zr[j] * I3[j] + (1 - zr[j]) * br, Kr, I3[j], 1), 3)
o("st1.stated", 1 * (1 - zr[0]) * (1 + (1 - zr[0]) / zr.sum()), 3)
o("stbound", 2.8 ** 2 / (4 * .2 * 2.6), 2)
for J_ in (2, 10, 100):
    for r in (.1, .3, .5): o(f"eq{J_}.{int(10*r)}", (2 + (J_ - 2) * r) ** 2 / (4 * (1 - r) * (1 + (J_ - 1) * r)), 2)

# The total, corner with shock
K = A @ cell_cov(cs, shock=True) @ A.T
D = np.array([best(K, 900 * I3[j])[0] for j in range(3)]); P = D @ ys
o("T.obs", W @ ys, 1); o("T.best", W @ P, 1); B = W - W @ D; assert abs(B.sum()) < 1e-9
o("B", B @ ys, 1); o("shift", B @ ys / W.sum(), 3); o("varshift", B @ K @ B / W.sum() ** 2, 3)
for j in range(3):
    o(f"T{j+1}", P[j]); o(f"Ts{j+1}", P[j] + B @ ys / W.sum()); o(f"Tm{j+1}", mse(D[j], K, 900 * I3[j]), 1)
    assert np.isclose(mse(D[j] + B / W.sum(), K, 900 * I3[j]) - mse(D[j], K, 900 * I3[j]), B @ K @ B / W.sum() ** 2)
for c in (1.5, 2, 3, 5): o(f"kap{c:g}", (1 + c) ** 2 / (4 * c), 3)
l = 900 * W; dt = W @ D
o("tot.mse", mse(dt, K, l, 900 * W @ W), 0); o("tot.obs", mse(W, K, l, 900 * W @ W), 0)
o("tot.sd", mse(dt, K, l, 900 * W @ W) ** .5, 1); o("tot.sdobs", mse(W, K, l, 900 * W @ W) ** .5, 1)

# Uneven mistakes in the error variances with correlated errors: Corollary (c) needs equal ones
R2 = np.array([[1, .95], [.95, 1]]); I2 = np.eye(2); Kt = I2 + R2 * np.sqrt(np.outer([8, 12], [8, 12])); Ka = I2 + 10 * R2
o("un.ratio", mse(best(Ka, I2[0])[0], Kt, I2[0], 1) / mse(best(Kt, I2[0])[0], Kt, I2[0], 1), 2)
o("un.bound", 2 ** 2 / (4 * .8 * 1.2), 2)
for name, s_, r_ in (("100", 100, .95), ("99", 100, .99)):
    Ru = np.array([[1, r_], [r_, 1]]); Kt = I2 + s_ * Ru * np.sqrt(np.outer([.8, 1.2], [.8, 1.2])); Ka = I2 + s_ * Ru
    o("un.ratio" + name, mse(best(Ka, I2[0])[0], Kt, I2[0], 1) / mse(best(Kt, I2[0])[0], Kt, I2[0], 1), 2)
o.save()
