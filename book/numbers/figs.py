"""Coordinates of the figures. Exact values from the design, except fig. one-errors (cohort 2 as drawn) and the means in factor-pull."""
import numpy as np
from common import *

o = Out("figs")
# one-errors: cohort 2, years 1 to 6
cs = cells({2}); L = 200 + cs[0]["level"]
o("f.L", L); o("f.Lmid", (200 + L) / 2)
for c in cs: o(f"f.Y{c['year']:g}", L + c["noise"])
# best-triangle: sides are root mean squares; cohort 2 of the corner
K = np.diag([1125, 1800, 4500.0]); l = np.array([0, 900.0, 0]); d = np.array([4, 10, 1]) / 15; own = np.array([0, 1.0, 0])
b, p, m = mse(d, K, l), (own - d) @ K @ (own - d), mse(own, K, l)
assert np.allclose([b, p, m], [600, 300, 900]) and np.isclose((own - d) @ (K @ d - l), 0)
o("f.b", b ** .5, 3); o("f.p", p ** .5, 3)
# factor-pull: the three cohort means and premiums
c3 = cells({1, 2, 3}, {1, 2, 3, 4}); y = mean_matrix(c3) @ np.array([c["mean"] + c["level"] + c["noise"] for c in c3])
z = np.array([.8, .5, .2]); mu = z @ y / z.sum(); o("f.mu", mu)
for j in range(3): o(f"f.y{j+1}", y[j]); o(f"f.P{j+1}", z[j] * y[j] + (1 - z[j]) * mu)
# stairs-steps: cohort 2; stairs-all: every cohort, both read from the chapter's own numbers
import re
n4 = dict(re.findall(r"\\defnum\{(.+?)\}\{(.+?)\}", (HERE / "ch04.tex").read_text()))
for k in ("line", "half"): o("f." + k, float(n4[k]), 1)
order = sorted(range(1, 11), key=lambda j: (-float(n4[f"p{j}.w"]), j))
for r, j in enumerate(order, 1):
    o(f"f.r{r}.name", f"{j}"); o(f"f.r{r}.w", n4[f"p{j}.w"])
    for k in "cfoa": o(f"f.r{r}.{k}", float(n4[f"p{j}.{k}"]), 1)
o.save()
