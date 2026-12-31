"""Shared by the number scripts: the data, exact covariances from the design, best rules, and writing the macros."""
import csv
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
TAU2, SIGMA2, OMEGA2 = 900.0, 9000.0, 400.0
SIGMA02, GAMMA12, GAMMA22 = 300.0, 450.0, 200.0


def cells(cohorts=None, years=None):
    with open(HERE.parent / "data" / "portfolio.csv") as f:
        out = [{k: float(v) for k, v in r.items()} for r in csv.DictReader(f)]
    return [r for r in out if (not cohorts or r["cohort"] in cohorts) and (not years or r["year"] in years)]


def cell_cov(cs, shock=False, yearly=False, group=False, group2=False):
    """Covariance of the cells: level and noise, and the terms asked for (shock; yearly; region and type levels)."""
    j = np.array([c["cohort"] for c in cs]); t = np.array([c["year"] for c in cs])
    w = np.array([c["volume"] for c in cs]); lam = np.array([c["loading"] for c in cs])
    K = TAU2 * (j[:, None] == j) + np.diag(SIGMA2 / w)
    if shock:
        K = K + OMEGA2 * np.outer(lam, lam) * (t[:, None] == t)
    if yearly:
        K = K + SIGMA02 * np.eye(len(cs))
    for on, key, v in ((group, "region", GAMMA12), (group2, "type", GAMMA22)):
        if on:
            g = np.array([c[key] for c in cs])
            K = K + v * (g[:, None] == g)
    return K


def mean_matrix(cs, weight=lambda c: c["volume"]):
    """Rows: cohorts; the weighted mean (by volume, unless told otherwise) of each cohort as a function of the cells."""
    js = sorted({c["cohort"] for c in cs})
    A = np.array([[weight(c) * (c["cohort"] == j) for c in cs] for j in js])
    return A / A.sum(1, keepdims=True)


def best(K, ell, X=None, x0=None):
    """Weights d and multipliers lam of the best linear unbiased rule, from the bordered system (K may be singular)."""
    n = len(ell)
    X = np.ones((n, 1)) if X is None else X
    x0 = np.ones(X.shape[1]) if x0 is None else x0
    q = X.shape[1]
    B = np.block([[K, -X], [X.T, np.zeros((q, q))]])
    s = np.linalg.lstsq(B, np.concatenate([ell, x0]), rcond=1e-12)[0]
    assert np.allclose(B @ s, np.concatenate([ell, x0])), "the bordered system has no solution"
    return s[:n], s[n:]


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
        import sys
        new = "\n".join(self.lines) + "\n"
        if "--check" in sys.argv:
            same = self.path.read_text() == new
            print(self.path.name, "ok" if same else "DIFFERS"); sys.exit(not same)
        self.path.write_text(new); print(new)
