"""A model: a mean plus error terms, added up."""
import numpy as np
from .data import as_data
from .rule import Best
from .solve import Diagonal, Full, Table
from .terms import ErrorTerm, Level, Mean, Noise, Part, Tariff


def _add(a, b):
    """Add covariance matrices, where a vector stands for a diagonal one."""
    if a.ndim == b.ndim:
        return a + b
    vector, matrix = (a, b) if a.ndim == 1 else (b, a)
    out = matrix.copy()
    out[np.diag_indices_from(out)] += vector
    return out


def _merge(columns, n):
    """Number the rows so that two rows get the same number exactly when they agree in every column. Also the first row of each number."""
    code = np.zeros(n, int)
    for c in columns:
        values, label = np.unique(c, return_inverse=True)
        code = np.unique(code * len(values) + label, return_inverse=True)[1]
    return code, np.unique(code, return_index=True)[1]


class Model:
    """A sum such as `Tariff(200) + Level(900) + Noise(9000)`.

    model.fit(data)     the best premium for each cohort
    model.mse(rule)     the mean squared error of any rule, if this model is right
    model.price(rule)   what the rule costs: its mean squared error less that of the best one
    model.loss(rule)    the same as a share of the smallest error
    model.simulate(portfolio, seed=1, shape=Gamma(4))   drawn data, for given cohorts, years and volumes
    """

    def __init__(self, parts):
        self.parts = tuple(parts)
        if sum(isinstance(p, Mean) for p in self.parts) > 1:
            raise ValueError("a model has at most one unknown mean")
        self.terms = [p for p in self.parts if isinstance(p, ErrorTerm)]
        self.noise = [t for t in self.terms if isinstance(t, Noise)]
        self.common = [t for t in self.terms if not isinstance(t, Noise)]
        self.wanted = [t for t in self.terms if t.wanted]

    def __add__(self, other):
        if not isinstance(other, (Part, Model)):
            return NotImplemented
        return Model(self.parts + (other.parts if isinstance(other, Model) else (other,)))

    def __repr__(self):
        return " + ".join(map(repr, self.parts))

    def __eq__(self, other):
        return isinstance(other, Model) and self.parts == other.parts

    def __hash__(self):
        return hash(self.parts)

    # ---------- what the model says about rows ----------
    def _known(self, rows):
        return sum((p.value(rows) for p in self.parts if isinstance(p, Tariff)), np.zeros(len(rows)))

    def _unknown(self, rows):
        """X: one column for each unknown mean."""
        return np.ones((len(rows), sum(isinstance(p, Mean) for p in self.parts)))

    def _noise(self, rows):
        """The noise variance of each row."""
        return sum((t.variances(rows) for t in self.noise), np.zeros(len(rows)))

    def _common(self, rows):
        """Covariances of all terms but the noise; a vector if no two rows have anything in common."""
        alone = [t.alone(rows) for t in self.common]
        if all(a is not None for a in alone):
            return sum(alone, np.zeros(len(rows)))
        return sum(t.cov(rows, rows) for t in self.common)

    def _with_target(self, rows, targets):
        """L, and the variance of each target."""
        if len(self.wanted) == 1 and self.wanted[0].alone(rows) is not None:
            L = self.wanted[0].pick(rows, targets)
        else:
            L = Table(sum((t.cov(rows, targets) for t in self.wanted), np.zeros((len(rows), len(targets)))))
        return L, sum((t.variances(targets) for t in self.wanted), np.zeros(len(targets)))

    def _covariances(self, data):
        """K for the rows of the data as they are, a vector if diagonal."""
        rows = data.rows
        K = _add(self._common(rows), self._noise(rows))
        if data.source is None:
            return K
        M = data.matrix
        return M * K @ M.T if K.ndim == 1 else M @ K @ M.T

    def cov(self, data):
        """The covariance matrix of the costs."""
        K = self._covariances(as_data(data))
        return np.diag(K) if K.ndim == 1 else K

    # ---------- the best rule ----------
    def _solution(self, data, fast=True):
        rows = data.rows
        targets, X0 = data.cohorts, self._unknown(data.cohorts)
        noise = self._noise(rows)
        if fast and data.source is None and (noise > 0).all():
            return self._merged(rows, noise, targets, X0)
        L, var = self._with_target(rows, targets)
        L, X = L.transposed(np.arange(len(targets))).T, self._unknown(rows)
        if data.source is not None:
            L, X = data.matrix @ L, data.matrix @ X
        return Full(self._covariances(data), Table(L), X, X0, var)

    def _merged(self, rows, noise, targets, X0):
        """Rows that differ only in their noise are replaced by their mean, weighted by one over its variance.
        Nothing is lost (chapter 2, `prop:means`)."""
        code, first = _merge([c for t in self.common for c in t.shared(rows)], len(rows))
        precision = np.bincount(code, 1 / noise)
        few = rows[first]
        K = _add(self._common(few), 1 / precision)
        L, var = self._with_target(few, targets)
        solution = (Diagonal if K.ndim == 1 else Full)(K, L, self._unknown(few), X0, var)
        return Merged(solution, code, 1 / noise / precision[code])

    def fit(self, data, fast=True):
        """The best premium for each cohort: unbiased, linear in the costs, with the smallest mean squared error.
        `fast=False` solves the full system without merging rows first; the answer is the same."""
        data = as_data(data)
        if not any(isinstance(p, (Mean, Tariff)) for p in self.parts):
            raise ValueError("say what the mean is: add Mean() if it is not known, or Tariff(200)")
        rows = data.rows
        known = self._known(rows)
        return Best(data, self, (known if data.source is None else data.matrix @ known, self._known(data.cohorts)), self._solution(data, fast))

    def factor(self, data):
        """Credibility factors. They exist when the best premium is a mixture of the own mean and one other figure,
        the same for all cohorts: one Level of the cohorts, and noise."""
        if [type(t) for t in self.common] != [Level] or self.common[0].by != "cohort" or not self.noise:
            raise ValueError(f"no credibility factor: in {self} the best premium is not a mixture of the cohort's own mean and one common figure")
        # the weight on the own data when the mean is known
        return Model(self.terms)._solution(as_data(data)).premium(np.ones(len(data)))

    # ---------- drawing data ----------
    def simulate(self, exposure, *, seed, shape, shapes=None, mean=None):
        """Data drawn from the model, for the rows of `exposure` (cohorts, years, volumes; any costs in it are ignored).

        The model gives the variances; the shape of the randomness is `shape`, `Gamma(4)` or `Normal()`, and `shapes`
        names exceptions by the term's column, `{"noise": Gamma(2, per="volume")}`. With `Mean()`, give the `mean` to draw with.
        The result has the columns of `exposure`, then `mean`, one column for each term, and `cost`, their sum.
        Every draw has its own stream, named by seed, term and labels, so a new term, cohort or year changes no earlier draw.
        """
        from .simulate import simulate
        return simulate(self, exposure, seed=seed, shape=shape, shapes=shapes, mean=mean)

    def simulate_many(self, exposure, repeats, *, seed, shape, shapes=None, mean=None):
        """`repeats` drawn data sets, one at a time, as `simulate` but much faster and with other numbers (numpy's
        generator). Repeat number r does not depend on how many are asked for. The seed must not be negative."""
        from .simulate import simulate_many
        return simulate_many(self, exposure, repeats, seed=seed, shape=shape, shapes=shapes, mean=mean)

    # ---------- any rule ----------
    def _quadratic(self, data, D):
        """The variance of each row of D applied to the costs."""
        K = self._covariances(data)
        return D ** 2 @ K if K.ndim == 1 else np.einsum("ij,ij->i", D @ K, D)

    def _bias(self, rule):
        rows = rule.data.rows
        M = rule.data.matrix
        D = rule._weights() if M is None else rule._weights() @ M
        if not np.allclose(D @ self._unknown(rows), self._unknown(rule._rows)):
            raise ValueError("the weights do not sum to one, so with an unknown mean the error of this rule has no bound")
        return rule._constant() + D @ self._known(rows) - self._known(rule.data.cohorts)[rule._rows]

    def mse(self, rule):
        """The mean squared error of a rule for its cohorts, if this model is right."""
        data, D, bias = rule.data, rule._weights(), self._bias(rule)
        rows = data.rows
        L, var = self._with_target(rows, data.cohorts)
        L = L.transposed(rule._rows)
        if data.source is not None:
            L = L @ data.matrix.T
        return rule._out(self._quadratic(data, D) - 2 * (D * L).sum(1) + var[rule._rows] + bias ** 2)

    def price(self, rule):
        """The mean square of the difference from the best premium, which is the extra error (chapter 2, `thm:price`)."""
        bias = self._bias(rule)
        best = self._solution(rule.data).weights(rule._rows)
        return rule._out(self._quadratic(rule.data, rule._weights() - best) + bias ** 2)

    def loss(self, rule):
        """The price as a share of the smallest mean squared error: 0.1 is 10 per cent more than necessary."""
        return self.price(rule) / rule._out(self._solution(rule.data).error[rule._rows])


class Merged:
    """The solution for merged rows, told in terms of the rows before merging."""

    def __init__(self, solution, code, share):
        self.solution, self.code, self.share, self.error = solution, code, share, solution.error

    def premium(self, y):
        return self.solution.premium(np.bincount(self.code, self.share * y))

    def weights(self, targets):
        return self.solution.weights(targets)[:, self.code] * self.share
