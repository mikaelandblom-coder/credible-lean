"""Numbers of chapter 1. Data: cohort 2, years 1 to 6, mean, level and noise."""
import numpy as np
from common import *

o = Out("ch01")
cs = cells({2}); w = np.array([c["volume"] for c in cs]); y = np.array([c["mean"] + c["level"] + c["noise"] for c in cs])
o("one.true", 200 + cs[0]["level"])
for t in range(1, 7):
    W = w[:t].sum(); m = w[:t] @ y[:t] / W; z = W / (W + 10)
    o(f"one.w{t}", f"{w[t-1]:g}"); o(f"one.y{t}", y[t-1]); o(f"one.W{t}", f"{W:g}"); o(f"one.m{t}", m); o(f"one.z{t}", z, 3)
    o(f"one.P{t}", z * m + (1 - z) * 200); o(f"one.mse{t}", 900 * (1 - z), 0); o(f"one.own{t}", 9000 / W, 0)
    assert np.isclose(900 * (1 - z), 9000 / (W + 10))

W4 = w[:4].sum(); m4 = w[:4] @ y[:4] / W4; zw = W4 / (W4 + 20)  # kappa taken as 20 instead of 10
o("one.Pw", zw * m4 + (1 - zw) * 200); assert np.isclose(900 * zw**2 + 900 * (1 - zw) ** 2, 500)
a = cs[0]["level"]; o("one.given", 900 / 4 + a * a / 4, 0)  # error of the best mixture for this cohort's own level


def mse1(z, x):  # in units of the level variance; x = w / kappa
    return z * z / x + (1 - z) ** 2


for x in (.25, 1, 4, 16):
    b = 1 / (1 + x); k = f"{x:g}"
    o(f"sq.{k}.z", x / (1 + x), 3); s = min(1, (x / 8) ** .5); o(f"sq.{k}.s", s, 3); o(f"sq.{k}.p", 100 * (mse1(s, x) / b - 1), 2)
    for c in (.25, .5, 2, 4):
        z = x / (x + c); r = mse1(z, x) / b - 1; assert np.isclose(r, x * (c - 1) ** 2 / (x + c) ** 2)
        o(f"k{c:g}.{k}", 100 * r, 2)
# square-root rule, full at 8 kappa: largest loss over a fine grid of volumes
g = 10 ** np.linspace(-6, 4, 200001); lo = (np.minimum(1, (g / 8) ** .5) - g / (1 + g)) ** 2 * (1 + g) ** 2 / g
assert abs(lo.max() - 1 / 8) < 1e-3
x = 15 - 224 ** .5  # where sqrt(x / 8) = 2 x / (1 + x)
assert abs((x / 8) ** .5 - 2 * x / (1 + x)) < 1e-9 and 29 < 1 / x < 31
for c in (2, 4): o(f"kmax{c}", 100 * (c - 1) ** 2 / (4 * c), 2)
o("lim", (2 * 900 + 900) ** .5, 1)
o("limW", (2 * 900 + 9000 / 40) ** .5, 1)
o.save()
