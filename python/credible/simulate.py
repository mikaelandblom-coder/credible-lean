"""Drawing data from a model.

A model states variances only, so to draw from it the *shape* of each term's randomness must be chosen too, and it is an argument
of the call. Only this file knows about shapes: fitting and pricing do not import it, and depend on means and covariances alone.
"""
import hashlib
import math
import random
from dataclasses import dataclass
import numpy as np
from .data import Data, as_data
from .terms import ErrorTerm, Mean, SharedTerm, Tariff


# ---------- shapes: a draw with mean 0 and variance 1 ----------
@dataclass(frozen=True)
class Gamma:
    """A gamma variable with shape `k`, centred and scaled; skewed to the right, with skewness 2/sqrt(k).
    With `per`, the shape is `k` times that column, as for a mean over many policies."""
    k: float
    per: str | None = None

    def __post_init__(self):
        if not (np.isfinite(self.k) and self.k > 0):
            raise ValueError(f"the shape of a gamma variable must be positive, got {self.k}")

    def parameter(self, rows):
        k = np.full(len(rows), float(self.k))
        if self.per is not None:
            k = k * np.asarray(rows[self.per], float)
            if not (k > 0).all():
                raise ValueError(f"every {self.per} must be positive")
        return k

    def one(self, stream, k):
        """One draw from a `random.Random`."""
        whole = round(k)
        if 1 <= whole <= 1000 and abs(k - whole) < 1e-9:    # a sum of exponential variables, as the book's design has it
            g = -sum(math.log(1.0 - stream.random()) for _ in range(whole))
            k = whole
        else:
            g = stream.gammavariate(k, 1.0)
        return (g - k) / math.sqrt(k)

    def many(self, generator, k):
        """Draws from a numpy generator."""
        return (generator.standard_gamma(k) - k) / np.sqrt(k)


@dataclass(frozen=True)
class Normal:
    """The normal shape: symmetric."""

    def parameter(self, rows):
        return np.zeros(len(rows))

    def one(self, stream, _):
        return stream.gauss(0.0, 1.0)

    def many(self, generator, k):
        return generator.standard_normal(len(k))


# ---------- who shares a draw ----------
def _text(value):
    """A label as part of a stream's name: 1 and 1.0 are the same cohort (a csv file gives the second)."""
    return str(int(value)) if isinstance(value, float) and value.is_integer() else str(value)


def _shared_draws(term, rows):
    """The names of the draws of a shared term, the first row of each, and which draw every row gets."""
    values, first, of = np.unique(rows[term.by], return_index=True, return_inverse=True)
    names = [_text(v) for v in values.tolist()]
    return [f"0/{v}" if term.by == "year" else f"{v}/0" for v in names], first, of


def _row_draws(rows):
    """The same for noise, one draw for each row, named by cohort and year. A second row with the same two gets its own."""
    n = len(rows)
    cohort = rows["cohort"].tolist()
    year = rows["year"].tolist() if "year" in rows else [0] * n
    names, seen = [], {}
    for c, t in zip(cohort, year):
        name = f"{_text(c)}/{_text(t)}"
        seen[name] = seen.get(name, 0) + 1
        names.append(name if seen[name] == 1 else f"{name}/{seen[name]}")
    return names, np.arange(n), np.arange(n)


# ---------- drawing ----------
def _plan(model, exposure, shape, shapes, mean):
    """What both ways of drawing need: the rows, the mean of each, and for each term its column, scale and draws."""
    rows = as_data(exposure)
    if rows.source is not None:
        raise ValueError("draw single observations, not combinations of rows")
    if not any(isinstance(p, (Mean, Tariff)) for p in model.parts):
        raise ValueError("say what the mean is: add Tariff(200), or Mean() and give mean=")
    unknown = any(isinstance(p, Mean) for p in model.parts)
    if unknown != (mean is not None):
        raise ValueError("Mean() is not known to the model: give the value to draw with, mean=200" if unknown
                         else "the model's mean is known, so mean= has no use")
    level = model._known(rows) + (mean if unknown else 0.0)

    shapes = dict(shapes or {})
    columns = [t.column for t in model.terms]
    read = {"cohort", "year", "volume", "cost", "mean"}
    for p in model.parts:
        read |= {getattr(p, a, None) for a in ("rate", "by", "loading", "per")}
    for name in columns:
        if columns.count(name) > 1:
            raise ValueError(f"two terms have the column {name!r}: give one of them another with name=")
        if name in read or "/" in name:
            raise ValueError(f"a term cannot have the column {name!r}: give it another with name=")
    if set(shapes) - set(columns):
        raise ValueError(f"shapes names {', '.join(map(repr, set(shapes) - set(columns)))}; the terms' columns are {', '.join(columns)}")

    draws = []
    for term in model.terms:
        s = shapes.get(term.column, shape)
        if not isinstance(s, (Gamma, Normal)):
            raise TypeError(f"a shape is Gamma(k) or Normal(), got {s!r}")
        shared = isinstance(term, SharedTerm)
        names, first, of = _shared_draws(term, rows) if shared else _row_draws(rows)
        parameter = s.parameter(rows)
        if not np.allclose(parameter, parameter[first][of]):
            raise ValueError(f"the shape of {term.column!r} varies between rows that share one draw")
        if shared:
            load, sd = term._load(rows), math.sqrt(term.variance)
        else:
            load, sd = np.ones(len(rows)), np.sqrt(term.variances(rows))
        draws.append((term.column, load, sd, s, parameter[first], names, of))
    return rows, level, draws


def _data(rows, level, terms):
    columns = {k: v for k, v in rows.columns.items() if k != "cost"}
    return Data(columns, mean=level, **terms, cost=sum(terms.values(), level))


def simulate(model, exposure, *, seed, shape, shapes=None, mean=None):
    rows, level, draws = _plan(model, exposure, shape, shapes, mean)
    terms = {}
    for column, load, sd, s, parameter, names, of in draws:
        z = np.array([s.one(random.Random(f"{seed}/{column}/{name}"), k) for name, k in zip(names, parameter.tolist())])
        terms[column] = load * (sd * z[of])
    return _data(rows, level, terms)


def simulate_many(model, exposure, repeats, *, seed, shape, shapes=None, mean=None):
    rows, level, draws = _plan(model, exposure, shape, shapes, mean)        # checked now, not at the first repeat
    tags = [int.from_bytes(hashlib.sha256(d[0].encode()).digest()[:8], "big") for d in draws]

    def one(repeat):
        terms = {}
        for tag, (column, load, sd, s, parameter, _, of) in zip(tags, draws):
            z = s.many(np.random.default_rng([seed, repeat, tag]), parameter)
            terms[column] = load * (sd * z[of])
        return _data(rows, level, terms)

    return (one(r) for r in range(repeats))
