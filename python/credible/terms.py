"""The parts of a model. A later chapter adds an error term here, and only here.

An observation is a mean plus error terms. An error term is described by its covariances alone:

    cov(rows, others)   the covariances of the term between two sets of rows, as a matrix
    shared(rows)        columns; rows that agree in all of them have the very same value of the term
    wanted              whether the term belongs to what we estimate (a level does, noise does not)

    variances(rows)     the variance of the term in each row

and `column`, the name its values have in drawn data (`simulate.py`), which `name=` changes.

`Noise` is the one term that is never shared, so it has `variances` only.
"""
from dataclasses import dataclass
import numpy as np
from .data import labels
from .solve import Pick


class Part:
    """Parts are added up to a model with `+`."""

    def __add__(self, other):
        from .model import Model
        return Model((self,)) + other


def _variance(x):
    if not (np.isfinite(x) and x >= 0):
        raise ValueError(f"a variance must be a number that is not negative, got {x}")


# ---------- the mean ----------
@dataclass(frozen=True)
class Mean(Part):
    """A mean that is not known, the same for all rows. It is estimated from the data."""

    def __repr__(self):
        return "Mean()"


@dataclass(frozen=True)
class Tariff(Part):
    """A mean that is known: a number, or the name of a column."""
    rate: float | str

    def value(self, rows):
        return np.asarray(rows[self.rate], float) if isinstance(self.rate, str) else np.full(len(rows), float(self.rate))

    def __repr__(self):
        return f"Tariff({self.rate!r})"


# ---------- error terms ----------
class ErrorTerm(Part):
    wanted = False
    name = None

    @property
    def column(self):
        raise NotImplementedError

    def _named(self):
        return f", name={self.name!r}" if self.name else ""

    def cov(self, rows, others):
        raise NotImplementedError

    def shared(self, rows):
        raise NotImplementedError

    def variances(self, rows):
        raise NotImplementedError

    def alone(self, rows):
        """The variances, if no two rows have anything of this term in common. Otherwise None."""
        return None


class SharedTerm(ErrorTerm):
    """One draw for each value of the column `by` (or each combination, if `by` names several), times the row's loading if there is one."""
    loading = None

    def _load(self, rows):
        return np.ones(len(rows)) if self.loading is None else np.asarray(rows[self.loading], float)

    def cov(self, rows, others):
        same = labels(rows, self.by)[:, None] == labels(others, self.by)
        return self.variance * same * self._load(rows)[:, None] * self._load(others)

    def shared(self, rows):
        return [labels(rows, self.by)] + ([] if self.loading is None else [rows[self.loading]])

    def variances(self, rows):
        return self.variance * self._load(rows) ** 2

    def alone(self, rows):
        return self.variances(rows) if len(np.unique(labels(rows, self.by))) == len(rows) else None

    def pick(self, rows, others):
        """`cov(rows, others)` when `alone(rows)`: then each of the others meets at most one row."""
        label, other = labels(rows, self.by), labels(others, self.by)
        order = np.argsort(label)
        label = label[order]
        at = np.minimum(np.searchsorted(label, other), len(rows) - 1)
        row = order[at]
        return Pick(len(rows), row, self.variance * (label[at] == other) * self._load(rows)[row] * self._load(others))


@dataclass(frozen=True)
class Level(SharedTerm):
    """How a cohort differs from the mean, the same in all its rows. With `by` another column: the level of a group."""
    variance: float
    by: str = "cohort"
    name: str | None = None
    wanted = True

    @property
    def column(self):
        return self.name or ("level" if self.by == "cohort" else f"level_{self.by}")

    def __post_init__(self):
        _variance(self.variance)

    def __repr__(self):
        by = "" if self.by == "cohort" else f", by={self.by!r}"
        return f"Level({self.variance:g}{by}{self._named()})"


@dataclass(frozen=True)
class Shock(SharedTerm):
    """An error that hits all cohorts in the same year, each as strongly as the column `loading` says (equally, if not given).
    With `by=("region", "year")`: one for each region and year, shared by the cohorts of the region."""
    variance: float
    loading: str | None = None
    by: str | tuple = "year"
    name: str | None = None

    def __post_init__(self):
        _variance(self.variance)

    @property
    def column(self):
        return self.name or ("shock" if self.by == "year" else "_".join(("shock", self.by) if isinstance(self.by, str) else ("shock", *self.by)))

    def __repr__(self):
        more = (f", loading={self.loading!r}" if self.loading else "") + (f", by={self.by!r}" if self.by != "year" else "")
        return f"Shock({self.variance:g}{more}{self._named()})"


@dataclass(frozen=True)
class Noise(ErrorTerm):
    """Chance, new in every row, with variance `variance / volume`. With `per=None` it does not shrink with volume."""
    size: float
    per: str | None = "volume"
    name: str | None = None

    def __post_init__(self):
        _variance(self.size)

    @property
    def column(self):
        return self.name or ("noise" if self.per == "volume" else f"noise_{self.per or 'flat'}")

    def variances(self, rows):
        if self.per is None:
            return np.full(len(rows), float(self.size))
        volume = np.asarray(rows[self.per], float)
        if not (volume > 0).all():
            raise ValueError(f"every {self.per} must be positive")
        return self.size / volume

    def __repr__(self):
        per = "" if self.per == "volume" else f", per={self.per!r}"
        return f"Noise({self.size:g}{per}{self._named()})"
