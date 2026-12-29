"""Numbers of chapter 3. Data: means of cohorts 1 to 3 over years 1 to 4."""
import numpy as np
from common import *

o = Out("ch03")
cs = cells({1, 2, 3}, {1, 2, 3, 4}); A = mean_matrix(cs)
y = A @ np.array([c["mean"] + c["level"] + c["noise"] for c in cs])
ys = A @ np.array([c["mean"] + c["level"] + c["noise"] + c["shock"] for c in cs])
W = np.array([40, 10, 2.5]); z = W / (W + 10); b = z / z.sum()
I3 = np.eye(3)
assert np.allclose(z, [.8, .5, .2]) and np.allclose(b, [8/15, 1/3, 2/15])
mu = b @ y; o("mu", mu)
P = z * y + (1 - z) * mu
K0 = np.diag([1125, 1800, 4500.0])
for j in range(3):
    o(f"y{j+1}", y[j]); o(f"P{j+1}", P[j])
    d, _ = best(K0, TAU2 * I3[j]); m = mse(d, K0, TAU2 * I3[j])
    assert np.isclose(d @ y, P[j]) and np.isclose(m, 900 * (1 - z[j]) * (1 + (1 - z[j]) / z.sum()))
    o(f"m{j+1}", m, 0); o(f"known{j+1}", 900 * (1 - z[j]), 0); o(f"extra{j+1}", m - 900 * (1 - z[j]), 0)
o("tot", W @ y, 1); assert np.isclose(W @ y, W @ P)
o("vol", W @ y / W.sum())

# One error of variance 100 shared by all three means: naive factor from the whole error variance
v = 9000 / W; K1 = K0 + 100
zn = 900 / (900 + v + 100); o("zn", zn[1], 3)
bn = zn / zn.sum(); dn = zn[1] * I3[1] + (1 - zn[1]) * bn
d, _ = best(K1, 900 * I3[1]); assert np.allclose(d, [4/15, 2/3, 1/15]) and np.isclose(mse(d, K1, 900 * I3[1]), 700)
o("nmse", mse(dn, K1, 900 * I3[1]), 1)

# Two cohorts, v = 100 and 1600, c = 200
K2 = np.array([[1000, 200], [200, 2500.0]]); I2 = np.eye(2)
d, _ = best(K2, 900 * I2[0]); assert np.allclose(d, [32/31, -1/31])
o("two.mse", mse(d, K2, 900 * I2[0]), 1)
assert np.isclose(mse(I2[0], K2, 900 * I2[0]), 100)
bb, _ = best(K2, np.zeros(2)); o("two.b1", bb[0], 3); o("two.b2", bb[1], 3)
assert np.isclose(900 / 800 + (1 - 900 / 800) * bb[0], 32 / 31)
d, _ = best(K2, 900 * I2[1]);
o("two.z2", 900 / 2300, 3); o("two.d22", d[1], 3); assert np.isclose(d[1], 900/2300 + (1 - 900/2300) * bb[1])
o("two.mse2", mse(d, K2, 900 * I2[1]), 1)

# The year shock in the corner: three means
K = A @ cell_cov(cs, shock=True) @ A.T
V = K - 900 * I3; s = np.sqrt(np.diag(V))
for i in range(3):
    o(f"ys{i+1}", ys[i])
    for j in range(i, 3):
        o(f"V{i+1}{j+1}", V[i, j], 1)
        if j > i: o(f"r{i+1}{j+1}", V[i, j] / s[i] / s[j], 3)
for j in range(3):
    d, _ = best(K, 900 * I3[j]); d0 = z[j] * I3[j] + (1 - z[j]) * b
    for i in range(3):
        o(f"d{j+1}{i+1}", d[i], 3); o(f"b{j+1}{i+1}", d0[i], 3)
    o(f"sm{j+1}", mse(d, K, 900 * I3[j]), 1); o(f"so{j+1}", mse(d0, K, 900 * I3[j]), 1)
    pr = (d - d0) @ K @ (d - d0); o(f"sp{j+1}", pr, 1)
    assert np.isclose(pr, mse(d0, K, 900 * I3[j]) - mse(d, K, 900 * I3[j]))
    o(f"sP{j+1}", d @ ys); o(f"sB{j+1}", d0 @ ys)

# Seven alike cohorts, errors of cohorts 1 and 2 with covariance 300
K7 = 1800 * np.eye(7); K7[0, 1] = K7[1, 0] = 300; l7 = 900 * np.eye(7)[0]
d, _ = best(K7, l7); assert np.allclose(d[2:], d[2])
o("sev1", d[0], 3); o("sev2", d[1], 3); o("sev3", d[2], 3); o("sev.mse", mse(d, K7, l7), 1)
d0 = np.full(7, 1/14); d0[0] += .5
o("sev.bs", mse(d0, K7, l7), 1)
o.save()
