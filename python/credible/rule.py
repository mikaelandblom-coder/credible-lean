"""Rules: premiums computed from data as a constant plus a weighted sum of the costs, one for each cohort."""
import copy
from functools import cached_property
import numpy as np
from .data import as_data


class Rule:
    """A premium for each cohort. `rule[2]` is the one for cohort 2, and then every answer is a number and not a list.

    Rules can be mixed: `0.3 * own_mean(data) + 0.7 * average(data)`, or `0.3 * own_mean(data) + 0.7 * 200`.
    """
    __array_ufunc__ = None                          # so that `array * rule` comes here and not to numpy

    def __init__(self, data, weights, constant=0.0, rows=None, single=None):
        self.data, self._D = data, weights
        self._rows = np.arange(len(data.cohorts)) if rows is None else rows
        self._single = ("cohort" not in data.rows) if single is None else single
        self._c = np.broadcast_to(np.asarray(constant, float), len(self._rows))

    # Everything below works with one row per cohort in self._rows; `_out` turns one row into a number.
    def _out(self, x):
        return (x[0].item() if x.ndim == 1 else x[0]) if self._single else x

    def _weights(self):
        return self._D

    def _constant(self):
        return self._c

    def _premium(self):
        return self._constant() + self._weights() @ self.data["cost"]

    @property
    def cohorts(self):
        return self._out(self.data.cohorts.names[self._rows])

    @property
    def weights(self):
        """The weight of each row of the data."""
        return self._out(self._weights())

    @property
    def constant(self):
        """The part that does not depend on the costs."""
        return self._out(self._constant())

    @property
    def premium(self):
        return self._out(self._premium())

    def _position(self, cohort):
        at = np.flatnonzero(self.data.cohorts.names[self._rows] == cohort)
        if not len(at):
            raise KeyError(f"no cohort {cohort!r}")
        return at

    def __getitem__(self, cohort):
        at = self._position(cohort)
        return Rule(self.data, self._weights()[at], self._constant()[at], self._rows[at], True)

    # ---------- mixing ----------
    def __mul__(self, z):
        if isinstance(z, Rule):
            return NotImplemented
        z = np.broadcast_to(np.asarray(z, float), len(self._rows))
        return Rule(self.data, z[:, None] * self._weights(), z * self._constant(), self._rows, self._single)

    def __truediv__(self, z):
        return self * (1 / np.asarray(z, float))

    def __add__(self, other):
        if not isinstance(other, Rule):
            return Rule(self.data, self._weights(), self._constant() + np.asarray(other, float), self._rows, self._single)
        if not (self.data.same_rows(other.data) and np.array_equal(self._rows, other._rows)):
            raise ValueError("only rules for the same cohorts, from the same data, can be mixed")
        return Rule(self.data, self._weights() + other._weights(), self._constant() + other._constant(), self._rows, self._single)

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + -other if isinstance(other, Rule) else self + -np.asarray(other, float)

    def __rsub__(self, other):
        return -self + other

    __rmul__, __radd__ = __mul__, __add__

    # ---------- printing ----------
    _shown = ("premium",)

    def __repr__(self):
        columns = {}
        for name in self._shown:
            try:
                columns[name] = np.atleast_1d(getattr(self, name))
            except (KeyError, ValueError):          # no costs, or no credibility factor in this model
                pass
        form = {"factor": "{:.3f}"}
        cells = [[n] + [form.get(n, "{:.2f}").format(x) for x in v] for n, v in columns.items()]
        if not (self._single and len(self.data.cohorts.names) == 1):
            cells.insert(0, ["cohort"] + [f"{c:g}" if isinstance(c, (int, float, np.number)) else str(c) for c in np.atleast_1d(self.cohorts)])
        if cells and len(cells[0]) > 21:
            cells = [c[:11] + ["..."] + c[-5:] for c in cells]
        widths = [max(map(len, c)) for c in cells]
        return "\n".join("  ".join(x.rjust(w) for x, w in zip(line, widths)) for line in zip(*cells))


class Best(Rule):
    """The best premium for each cohort under a model. Made by `model.fit(data)`."""
    _shown = ("premium", "factor", "mse")

    def __init__(self, data, model, known, solution):
        super().__init__(data, None)
        self.model, self._known, self._solution = model, known, solution

    def __getitem__(self, cohort):
        new = copy.copy(self)
        new.__dict__.pop("_w", None)
        new._rows, new._single = self._rows[self._position(cohort)], True
        return new

    @cached_property
    def _w(self):
        return self._solution.weights(self._rows)

    def _weights(self):
        return self._w

    def _constant(self):
        rows, targets = self._known                 # the known part of the mean, in the data and in the targets
        return targets[self._rows] - (self._weights() @ rows if rows.any() else 0.0)

    def _premium(self):                             # without the weights, which are many when the cohorts are
        rows, targets = self._known
        return targets[self._rows] + self._solution.premium(self.data["cost"] - rows)[self._rows]

    @property
    def mse(self):
        """The mean squared error, if the model is right."""
        return self._out(self._solution.error[self._rows])

    @property
    def factor(self):
        """The credibility factor: the weight on the cohort's own mean, the rest going to the tariff or the estimated mean."""
        return self._out(self.model.factor(self.data)[self._rows])


def average(data, by=None, weight="volume"):
    """The average of the costs, weighted by the column `weight` (all rows alike if None).
    The same for every cohort, or with `by` taken over the rows that agree with the cohort in that column."""
    data = as_data(data)
    w = np.ones(len(data)) if weight is None else np.asarray(data[weight], float)
    if by is None:
        W = np.tile(w, (len(data.cohorts), 1))
    else:
        W = w * (data[by] == data.cohorts[by][:, None])
    return Rule(data, W / W.sum(1, keepdims=True))


def own_mean(data):
    """Each cohort's own mean, weighted by volume."""
    return average(data, by="cohort")
