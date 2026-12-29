"""Numbers of chapter 2. Data: cohorts 1 to 3, years 1 to 4."""
import numpy as np
from common import *

o = Out("ch02")
cs = cells({1, 2, 3}, {1, 2, 3, 4})
w = np.array([c["volume"] for c in cs])
y = np.array([c["mean"] + c["level"] + c["noise"] for c in cs])
for c, v in zip(cs, y):
    o(f"y{c['cohort']:.0f}{c['year']:.0f}", v)
    o(f"ys{c['cohort']:.0f}{c['year']:.0f}", v + c["shock"])
    o(f"w{c['cohort']:.0f}{c['year']:.0f}", f"{c['volume']:g}")
A = mean_matrix(cs); W = np.array([40, 10, 2.5]); ybar = A @ y
truth = [200 + c["level"] for c in cs if c["year"] == 1]
for j in range(3):
    o(f"ybar{j+1}", ybar[j]); o(f"true{j+1}", truth[j])

# The best rule for cohort 2 from the three means
Kb = A @ cell_cov(cs) @ A.T
ell = TAU2 * np.eye(3)[1]
assert np.allclose(Kb, np.diag([1125, 1800, 4500]))
d, lam = best(Kb, ell)
assert np.allclose(d, [4/15, 2/3, 1/15]) and np.isclose(lam[0], 300) and np.isclose(mse(d, Kb, ell), 600)
o("best", d @ ybar)
rules = {"own": np.eye(3)[1], "vol": W / W.sum(), "avg": np.ones(3) / 3}
for k, r in rules.items():
    o(k + ".prem", r @ ybar); o(k + ".mse", mse(r, Kb, ell), 1); o(k + ".price", (r - d) @ Kb @ (r - d), 1)
    for i in range(3): o(f"{k}.d{i+1}", r[i], 3)
    assert np.isclose(mse(r, Kb, ell), 600 + (r - d) @ Kb @ (r - d))

# All twelve cells give the same premium
Kc = cell_cov(cs); lc = np.array([TAU2 * (c["cohort"] == 2) for c in cs])
dc, _ = best(Kc, lc)
assert np.allclose(dc, d @ A)

# With the total as a fourth figure: K singular, two sets of weights, one premium
B = np.vstack([np.eye(3), W / W.sum()]); K4 = B @ Kb @ B.T; y4 = B @ ybar
o("total", y4[3])
alt = np.array([0, .6, .05, .35])
assert np.linalg.matrix_rank(K4) == 3 and np.allclose(alt @ B, d) and np.isclose(alt @ y4, d @ ybar)

# If the noise variance follows the mean: 45 mu per unit of volume
K100 = np.diag(TAU2 + 45 * 100 / W); d100, _ = best(K100, ell)
o("d100", d100[1], 3)
o("d100.price", (d100 - d) @ Kb @ (d100 - d), 1); o("d100.priceb", (d - d100) @ K100 @ (d - d100), 1)
o("d100.mse", mse(d100, K100, ell), 1)

# Three terms: level, noise and shock, twelve cells
Ks = cell_cov(cs, shock=True); ds, ls = best(Ks, lc)
ys = y + np.array([c["shock"] for c in cs])
for c, x in zip(cs, ds):
    o(f"s{c['cohort']:.0f}{c['year']:.0f}", x, 3)
for j in (1, 2, 3):
    o(f"ssum{j}", sum(x for c, x in zip(cs, ds) if c["cohort"] == j), 3)
o("sh.lam", ls[0], 1); o("sh.mse", mse(ds, Ks, lc), 1); o("sh.old", mse(dc, Ks, lc), 1)
o("sh.price", (dc - ds) @ Ks @ (dc - ds), 1)
o("sh.prem", ds @ ys); o("sh.oldprem", dc @ ys)
assert np.isclose(mse(dc, Ks, lc), mse(ds, Ks, lc) + (dc - ds) @ Ks @ (dc - ds))
Km = A @ Ks @ A.T; dm, _ = best(Km, ell)
o("sh.means", mse(dm, Km, ell), 2); o("sh.mse2", mse(ds, Ks, lc), 2)
o.save()
