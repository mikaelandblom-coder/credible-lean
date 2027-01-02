"""The data: named columns with one row per observation."""
import csv
from functools import cached_property
import numpy as np


class Data:
    """Columns of equal length, one row per observation.

        Data(volume=[2, 3], cost=[146, 214])      one cohort
        Data(table)                               a dict or a data frame
        Data.read("portfolio.csv")

    `cost` is the observed cost per unit of `volume`. `cohort` says whose cost it is; without it all rows are one cohort.
    Any other column can be named in a term of a model. Costs may be left out: errors can be computed before there are any data.
    """

    def __init__(self, table=None, **columns):
        table = {} if table is None else {k: table[k] for k in table}
        self.columns = {str(k): np.asarray(v) for k, v in {**table, **columns}.items()}
        sizes = {k: v.shape for k, v in self.columns.items()}
        if not sizes or any(len(s) != 1 for s in sizes.values()) or len(set(sizes.values())) != 1 or 0 in next(iter(sizes.values())):
            raise ValueError(f"every column must be a list of the same length, at least 1; got {sizes}")
        self.source, self.matrix = None, None       # set when the rows are combinations of other rows

    @classmethod
    def read(cls, path):
        """A csv file with column names in its first line. Columns that hold only numbers become numbers."""
        with open(path, newline="") as f:
            names, *rows = [r for r in csv.reader(f) if r]
        def column(values):
            try:
                return [float(v) for v in values]
            except ValueError:
                return values
        return cls({n: column([r[i] for r in rows]) for i, n in enumerate(names)})

    def __len__(self):
        return len(next(iter(self.columns.values())))

    def __contains__(self, name):
        return name in self.columns

    def __getitem__(self, key):
        """`data["cost"]` is a column; `data[data["year"] <= 4]` the rows where this is true."""
        if isinstance(key, str):
            if key in self.columns:
                return self.columns[key]
            if key == "cohort" and self.source is None:
                return np.zeros(len(self), int)
            raise KeyError(f"the data have no column {key!r}; they have {', '.join(self.columns)}")
        if self.matrix is not None:
            raise TypeError("choose the rows before combining them")
        return Data({k: v[key] for k, v in self.columns.items()})

    def __repr__(self):
        return f"Data({len(self)} rows: {', '.join(self.columns)})"

    def same_rows(self, other):
        """Whether both hold the same observations."""
        if self is other:
            return True
        if self.columns.keys() != other.columns.keys() or len(self) != len(other) or (self.matrix is None) != (other.matrix is None):
            return False
        return (all(np.array_equal(v, other.columns[k]) for k, v in self.columns.items())
                and (self.matrix is None or np.array_equal(self.matrix, other.matrix) and self.source.same_rows(other.source)))

    @property
    def rows(self):
        """The single observations behind these rows."""
        return self if self.source is None else self.source

    @cached_property
    def cohorts(self):
        """What a rule gives a premium for: one row per cohort."""
        return Cohorts(self.rows)

    # Rows made of other rows. Their errors are the same combinations of the errors, so a model needs no change.
    def combine(self, matrix, **columns):
        """New rows, each a weighted sum of these: `matrix` has a row for each new one. `columns` describes them, if wanted."""
        matrix = np.atleast_2d(np.asarray(matrix, float))
        if matrix.shape[1] != len(self):
            raise ValueError(f"the matrix has {matrix.shape[1]} columns, the data {len(self)} rows")
        if "cost" in self:
            columns["cost"] = matrix @ self["cost"]
        new = Data(columns or {"row": np.arange(len(matrix))})
        new.source, new.matrix = self.rows, matrix if self.source is None else matrix @ self.matrix
        return new

    def means(self):
        """One row per cohort: its mean cost, weighted by volume, and its total volume."""
        names, of = np.unique(self["cohort"], return_inverse=True)
        weight = (of == np.arange(len(names))[:, None]) * self["volume"]
        return self.combine(weight / weight.sum(1, keepdims=True), cohort=names, volume=weight.sum(1))


def text(value):
    """A label as text: 1 and 1.0 are the same cohort (a csv file gives the second)."""
    return str(int(value)) if isinstance(value, float) and value.is_integer() else str(value)


def labels(rows, by):
    """The column `by`. For several columns, `("region", "year")`, one label for each combination: "1/3"."""
    if isinstance(by, str):
        return rows[by]
    return np.array(["/".join(map(text, values)) for values in zip(*(rows[b].tolist() for b in by))])


class Cohorts:
    """The cohorts of the data, sorted. A column has one value for each, and must not vary within a cohort."""

    def __init__(self, rows):
        self.rows = rows
        self.names, self._first, self._of = np.unique(rows["cohort"], return_index=True, return_inverse=True)

    def __len__(self):
        return len(self.names)

    def __getitem__(self, name):
        column = self.rows[name]
        values = column[self._first]
        if not np.array_equal(values[self._of], column):
            raise ValueError(f"{name!r} varies within a cohort, so it does not say what to estimate for the cohort")
        return values


def as_data(data):
    return data if isinstance(data, Data) else Data(data)
