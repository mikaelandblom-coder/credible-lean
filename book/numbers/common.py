"""Shared by the number scripts: the book's data, and writing the macros. The calculations are the library's (`python/credible`).

Chapters 1 and 2 use the library's own calls. Chapters 3 to 5 still work with matrices, through `cell_cov`, `best` and `mse`."""
import csv
import sys
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "python"))
from credible import Data, Level, Mean, Noise, Shock, Tariff, average, own_mean  # noqa: E402,F401
from credible.solve import best_weights as best  # noqa: E402,F401

TAU2, SIGMA2, OMEGA2 = 900.0, 9000.0, 400.0
SIGMA02, GAMMA12, GAMMA22 = 300.0, 450.0, 200.0


def portfolio(*terms, cohorts=None, years=None):
    """The book's data as the library wants them. The cost is the mean plus the columns named."""
    d = Data.read(HERE.parent / "data" / "portfolio.csv")
    keep = np.isin(d["cohort"], cohorts or d["cohort"]) & np.isin(d["year"], years or d["year"])
    d = d[keep]
    return Data(d.columns, cost=sum((d[t] for t in terms), d["mean"]))


def cells(cohorts=None, years=None):
    with open(HERE.parent / "data" / "portfolio.csv") as f:
        out = [{k: float(v) for k, v in r.items()} for r in csv.DictReader(f)]
    return [r for r in out if (not cohorts or r["cohort"] in cohorts) and (not years or r["year"] in years)]


def cell_cov(cs, shock=False, yearly=False, group=False, group2=False):
    """Covariance of the cells: level and noise, and the terms asked for (shock; yearly; region and type levels)."""
    model = Level(TAU2) + Noise(SIGMA2)
    for on, term in ((shock, Shock(OMEGA2, loading="loading")), (yearly, Noise(SIGMA02, per=None)),
                     (group, Level(GAMMA12, by="region")), (group2, Level(GAMMA22, by="type"))):
        model = model + term if on else model
    return model.cov(Data({k: [c[k] for c in cs] for k in cs[0]}))


def mean_matrix(cs, weight=lambda c: c["volume"]):
    """Rows: cohorts; the weighted mean (by volume, unless told otherwise) of each cohort as a function of the cells."""
    js = sorted({c["cohort"] for c in cs})
    A = np.array([[weight(c) * (c["cohort"] == j) for c in cs] for j in js])
    return A / A.sum(1, keepdims=True)


def mse(d, K, ell, v=TAU2):
    return float(d @ K @ d - 2 * d @ ell + v)


class Out:
    """Collects macros; use in the text as \\N{key}."""
    def __init__(self, name):
        self.path, self.lines = HERE / f"{name}.tex", [f"% Made by numbers/{name}.py. Do not edit."]

    def __call__(self, key, x, nd=2):
        s = x if isinstance(x, str) else f"{x + 0.0:.{nd}f}"
        if s.startswith("-"):
            s = r"\ensuremath{-}" + s[1:] if float(s) != 0 else s[1:]
        self.lines.append(f"\\defnum{{{key}}}{{{s}}}")
        return x

    def save(self):
        new = "\n".join(self.lines) + "\n"
        if "--check" in sys.argv:
            same = self.path.read_text() == new
            print(self.path.name, "ok" if same else "DIFFERS"); sys.exit(not same)
        self.path.write_text(new); print(new)
