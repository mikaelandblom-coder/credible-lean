"""The best unbiased linear rule from means and covariances. Arrays only.

Data y (n rows) with mean X beta and covariance K; targets (one column of L each) with mean X0 beta, covariance L with the
data and variance `var`. The best weights solve one linear system (the book's chapter 2):

    K d - X lam = l,     X' d = x0.

With no unknown mean, X has no columns and the system is K d = l.

`Full` solves it for any K, also a singular one. `Diagonal` is the closed form when K is diagonal, given as a vector.
Both have the same three answers: `error` (mean squared errors), `premium(y)` and `weights(rows)`.
"""
import numpy as np

TOLERANCE = 1e-8


class Pick:
    """A matrix with at most one number in each column: `value[j]` in row `row[j]`. Used for L with many cohorts."""

    def __init__(self, n, row, value):
        self.n, self.row, self.value = n, row, value

    def times(self, A):
        """The transpose of this matrix times A."""
        return (self.value * A[self.row].T).T

    def quadratic(self, k):
        """The diagonal of L' diag(1/k) L."""
        return self.value ** 2 / k[self.row]

    def transposed(self, columns):
        out = np.zeros((len(columns), self.n))
        out[np.arange(len(columns)), self.row[columns]] = self.value[columns]
        return out


class Table:
    """The same for an ordinary matrix."""

    def __init__(self, L):
        self.L = L

    def times(self, A):
        return self.L.T @ A

    def quadratic(self, k):
        return (self.L ** 2 / k[:, None]).sum(0)

    def transposed(self, columns):
        return self.L.T[columns]


class Diagonal:
    """K is the vector of variances, all positive: no matrix larger than the number of unknown means."""

    def __init__(self, k, L, X, X0, var):
        self.k, self.L, self.X = k, L, X
        XK = X.T / k
        gap = X0 - L.times(XK.T)                    # what the unknown mean still needs, one row per target
        self.inverse = np.linalg.inv(XK @ X)
        self.lam = gap @ self.inverse
        self.error = var - L.quadratic(k) + (gap * self.lam).sum(1)

    def premium(self, y):
        alone = self.L.times(y / self.k)            # as if the mean were zero
        return alone + self.lam @ (self.X.T @ (y / self.k))

    def weights(self, targets):
        return (self.L.transposed(targets) + self.lam[targets] @ self.X.T) / self.k


class Full:
    """Any covariance matrix K. If K is singular the weights need not be unique; the premium is."""

    def __init__(self, K, L, X, X0, var):
        K = np.diag(K) if K.ndim == 1 else K
        L = L.transposed(np.arange(len(var))).T
        n, q = X.shape
        scale = np.abs(K).max() or 1.0              # so that the size of the variances does not matter
        A = np.block([[K / scale, -X], [X.T, np.zeros((q, q))]])
        b = np.vstack([L / scale, X0.T])
        s = self._solve(A, b)
        self.D, self.lam = s[:n].T, s[n:].T * scale
        self.error = var - (L.T * self.D).sum(1) + (X0 * self.lam).sum(1)

    @staticmethod
    def _solve(A, b):
        """Any solution is a best rule, so it is enough to check that it is one."""
        good = lambda s: np.isfinite(s).all() and np.abs(A @ s - b).max() <= TOLERANCE * max(1.0, np.abs(b).max())
        try:
            s = np.linalg.solve(A, b)
            if good(s) and np.abs(s).max() < 1e6 * max(1.0, np.abs(b).max()):
                return s
        except np.linalg.LinAlgError:
            pass
        s = np.linalg.lstsq(A, b, rcond=1e-12)[0]
        if not good(s):
            raise ValueError("there is no best rule: the covariances do not fit together, or no weighted average is unbiased")
        return s

    def premium(self, y):
        return self.D @ y

    def weights(self, targets):
        return self.D[targets]


def best_weights(K, ell, X=None, x0=None):
    """Weights d and multipliers lam for one target, from the arrays themselves. One unknown mean unless X is given."""
    K, ell = np.asarray(K, float), np.asarray(ell, float)
    X = np.ones((len(ell), 1)) if X is None else X
    x0 = np.ones(X.shape[1]) if x0 is None else x0
    s = Full(K, Table(ell[:, None]), X, np.asarray(x0, float)[None], np.zeros(1))
    return s.D[0], s.lam[0]
