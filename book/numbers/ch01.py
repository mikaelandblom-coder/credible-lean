"""Numbers of chapter 1. Data: cohort 2, years 1 to 6, mean, level and noise."""
import runpy
import numpy as np
from common import *

o = Out("ch01")
d = portfolio("level", "noise", cohorts=[2]); a = d["level"][0]
one = Data(year=d["year"], volume=d["volume"], cost=d["cost"])      # what the chapter's table shows
model = Tariff(200) + Level(900) + Noise(9000)                      # kappa = 10
with_kappa = lambda f: Tariff(200) + Level(900) + Noise(9000 * f)   # kappa taken as f times the right value

o("one.true", 200 + a)
for t in range(1, 7):
    so_far = one[one["year"] <= t]; W = so_far["volume"].sum(); own = own_mean(so_far); best = model.fit(so_far)
    o(f"one.w{t}", f"{one['volume'][t-1]:g}"); o(f"one.y{t}", one["cost"][t-1]); o(f"one.W{t}", f"{W:g}"); o(f"one.m{t}", own.premium)
    o(f"one.z{t}", best.factor, 3); o(f"one.P{t}", best.premium); o(f"one.mse{t}", best.mse, 0); o(f"one.own{t}", model.mse(own), 0)
    assert np.isclose(best.factor, W / (W + 10)) and np.isclose(best.mse, 9000 / (W + 10)) and np.isclose(model.mse(own), 9000 / W)

four = one[one["year"] <= 4]; best = model.fit(four); wrong = with_kappa(2).fit(four)
o("one.Pw", wrong.premium); assert np.isclose(model.mse(wrong), 500) and np.isclose(model.mse(wrong), 450 + model.price(wrong))
# this cohort's own level: a fixed a enters the error as a^2, where a random one has tau^2 (prop:fixed)
o("one.given", (Tariff(200) + Level(a ** 2) + Noise(9000)).mse(best), 0)

# The loss of a wrong kappa and of the square-root rule, full at 8 kappa: one cohort for each volume
square_root = lambda d: (z := np.minimum(1, (d["volume"] / 80) ** .5)) * own_mean(d) + (1 - z) * 200
design = Data(cohort=range(4), volume=[2.5, 10, 40, 160]); x = design["volume"] / 10
loss = {c: model.loss(with_kappa(c).fit(design)) for c in (.25, .5, 2, 4)}
for c in loss: assert np.allclose(loss[c], x * (c - 1) ** 2 / (x + c) ** 2)
for i, k in enumerate(("0.25", "1", "4", "16")):
    o(f"sq.{k}.z", model.fit(design).factor[i], 3); o(f"sq.{k}.s", square_root(design).weights[i, i], 3)
    o(f"sq.{k}.p", 100 * model.loss(square_root(design))[i], 2)
    for c in loss: o(f"k{c:g}.{k}", 100 * loss[c][i], 2)
fine = Data(cohort=range(2001), volume=10 * 10 ** np.linspace(-6, 4, 2001))     # the largest loss over a fine grid of volumes
assert abs(model.loss(square_root(fine)).max() - 1 / 8) < 1e-3
x = 15 - 224 ** .5  # where sqrt(x / 8) = 2 x / (1 + x)
assert abs((x / 8) ** .5 - 2 * x / (1 + x)) < 1e-9 and 29 < 1 / x < 31
for c in (2, 4): o(f"kmax{c}", 100 * (c - 1) ** 2 / (4 * c), 2)
o("lim", (2 * 900 + 900) ** .5, 1)
o("limW", (2 * 900 + 9000 / 40) ** .5, 1)

# The chapter's box "In Python" types in the table's own figures
box = runpy.run_path(str(HERE.parent / "python" / "ch01.py"))["data"]
assert np.array_equal(box["volume"], four["volume"]) and np.allclose(box["cost"], four["cost"], atol=1e-9)
o.save()
