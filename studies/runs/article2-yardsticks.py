# Article 2, Section 8, item 2: always fitting against the 5 % test under two yardsticks for the largest loss.
# Loss = error less that of the better of always fitting and the portfolio average. Yardstick 1: in units of the noise
# variance v' of a cohort mean. Yardstick 2: relative to the error of that better rate (as S246, part A).
# Exact calculation, no simulation: balanced, independent cohorts, normal data, T = 5, quadrature of article2-figure.py.
# Run: python3 studies/runs/article2-yardsticks.py > studies/runs/article2-yardsticks.out.txt  (seconds)
import contextlib, importlib, io, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    m = importlib.import_module("article2-figure")
Z = np.concatenate([[1e-4], np.arange(.01, .995, .005)])
print("J | rule | largest loss in units of v', at z | largest relative loss, at z")
for J in (6, 10, 30):
    e = m.excess(J)
    T = [(z, {k: e(z, k) for k in ("fit", "test5", "average")}) for z in Z]
    for r, name in (("fit", "always fit"), ("test5", "5 % test")):
        fx = [(x[r] - min(x["fit"], x["average"])) * z / (1 - z) for z, x in T]
        rl = [(x[r] - min(x["fit"], x["average"])) / (m.known(z, J) + min(x["fit"], x["average"])) for z, x in T]
        i, k = int(np.argmax(fx)), int(np.argmax(rl))
        print(f"{J:2d} | {name:10s} | {fx[i]:.4f} at {Z[i]:.4f} | {100 * rl[k]:.2f} % at {Z[k]:.4f}")
