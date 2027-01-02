"""Numbers of chapter 2. Data: cohorts 1 to 3, years 1 to 4."""
import numpy as np
from common import *

o = Out("ch02")
cells_ = portfolio("level", "noise", cohorts=[1, 2, 3], years=[1, 2, 3, 4])
shaken = portfolio("level", "noise", "shock", cohorts=[1, 2, 3], years=[1, 2, 3, 4])
name = [f"{j:.0f}{t:.0f}" for j, t in zip(cells_["cohort"], cells_["year"])]
for i, k in enumerate(name):
    o("y" + k, cells_["cost"][i]); o("ys" + k, shaken["cost"][i]); o("w" + k, f"{cells_['volume'][i]:g}")
means = cells_.means(); W = means["volume"]
assert np.allclose(W, [40, 10, 2.5])
for j in range(3):
    o(f"ybar{j+1}", means["cost"][j]); o(f"true{j+1}", 200 + cells_.cohorts["level"][j])

# The best rule for cohort 2 from the three means, and the price of three others
model = Mean() + Level(900) + Noise(9000)
K = model.cov(means); assert np.allclose(K, np.diag([1125, 1800, 4500]))
best = model.fit(means)[2]
assert np.allclose(best.weights, [4/15, 2/3, 1/15]) and np.isclose(best.mse, 600)
assert np.allclose(K @ best.weights - [0, 900, 0], 300)                          # lambda
o("best", best.premium)
for k, rule in (("own", own_mean(means)), ("vol", average(means)), ("avg", average(means, weight=None))):
    rule = rule[2]
    o(k + ".prem", rule.premium); o(k + ".mse", model.mse(rule), 1); o(k + ".price", model.price(rule), 1)
    for i in range(3): o(f"{k}.d{i+1}", rule.weights[i], 3)
    assert np.isclose(model.mse(rule), 600 + model.price(rule))

# All twelve cells give the same premium
twelve = model.fit(cells_)[2]
assert np.allclose(twelve.weights, model.fit(cells_, fast=False)[2].weights)
assert np.allclose(twelve.weights, best.weights @ means.matrix) and np.isclose(twelve.premium, best.premium) and np.isclose(twelve.mse, 600)

# With the total as a fourth figure: K singular, two sets of weights, one premium
four = means.combine(np.vstack([np.eye(3), W / W.sum()]))
o("total", four["cost"][3])
alt = np.array([0, .6, .05, .35])
assert np.linalg.matrix_rank(model.cov(four)) == 3 and np.isclose(model.fit(four)[2].premium, best.premium) and np.isclose(model.fit(four)[2].mse, 600)
assert np.allclose(alt @ four.matrix, twelve.weights) and np.isclose(alt @ four["cost"], best.premium)

# If the noise variance follows the mean: 45 mu per unit of volume, here at mu = 100
half = Mean() + Level(900) + Noise(4500); best100 = half.fit(means)[2]
o("d100", best100.weights[1], 3)
o("d100.price", model.price(best100), 1); o("d100.priceb", half.price(best), 1)
o("d100.mse", best100.mse, 1)

# Three terms: level, noise and shock, twelve cells
shock = model + Shock(400, loading="loading"); new = shock.fit(shaken)[2]; old = model.fit(shaken)[2]
for k, x in zip(name, new.weights):
    o("s" + k, x, 3)
for j in (1, 2, 3):
    o(f"ssum{j}", new.weights[shaken["cohort"] == j].sum(), 3)
lam = shock.cov(shaken) @ new.weights - 900 * (shaken["cohort"] == 2); assert np.allclose(lam, lam[0])
o("sh.lam", lam[0], 1); o("sh.mse", new.mse, 1); o("sh.old", shock.mse(old), 1)
o("sh.price", shock.price(old), 1)
o("sh.prem", new.premium); o("sh.oldprem", old.premium)
assert np.isclose(shock.mse(old), new.mse + shock.price(old))
o("sh.means", shock.fit(shaken.means())[2].mse, 2); o("sh.mse2", new.mse, 2)
o.save()
