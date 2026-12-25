"""EXPLORATION, no protocol: numbers behind Finding 195 (Buehlmann-Straub with its own random tau-hat^2 against the best rule).
Written after the results were seen; it repeats the checks, it does not test anything on fresh ground.
Normal claims, sigma^2 known (own noise variance 1 where volumes are equal), tau-hat^2 cut at zero. No simulation: the errors are
one-dimensional integrals over a chi-square (Gauss-Legendre, 600 points). "Best" = fixed weights with sum one, true moments.
  A  equal volumes, one correlation: portfolio's error over the best rules' error; the largest over a grid of tau^2; violations of the bounds
  B  the four numbers in Finding 49's correction
  C  two cohorts, any volumes, noise covariance 0 <= c <= v1: violations of max(v1, 2 best); of the lower bound at correlation 0
  D  the case the theorem leaves out, c > v1 (the larger cohort, strongly correlated): how far max(v1, 2 best) is exceeded
  E  the small cohort of two independent ones: no constant works
  F  independent right-skewed claims (outside the theorem's assumption): max(v1, 2 best) can fail; the law-free cap against own
     experience cannot. Enumeration of every outcome, no simulation. Counterexample found by the reviewer (AI) by search, repeated here.
Run: python3 studies/runs/random-fit-check.py   (needs numpy; a few seconds)
"""
from functools import lru_cache
from math import erfc, lgamma, log, sqrt
import numpy as np


@lru_cache(None)
def chi2(n):
    """Nodes and weights for a chi-square with n degrees of freedom (x = u^2 takes the singularity at 0 away)."""
    t, w = np.polynomial.legendre.leggauss(600)
    top = sqrt(n + 40 * sqrt(2 * n) + 60)
    u, w = (t + 1) / 2 * top, w / 2 * top
    x = u * u
    return x, w * np.exp((n / 2 - 1) * np.log(x) - x / 2 - n / 2 * log(2) - lgamma(n / 2)) * 2 * u


def equal(J, r, tau2):
    """Portfolio's error of the fit, and of the best rules; own noise variance 1."""
    n, g = J - 1, 1 - r
    M = tau2 + g
    x, w = chi2(n)
    q = M * x
    best = J - n * g * g / M
    return best + (w * q * (n / np.maximum(q, n) - g / M) ** 2).sum(), best


def two(a, b, r, tau2):
    """Error for cohort 1 of two with noise variances a, b: fit, best, covariance."""
    c = r * sqrt(a * b)
    M = a + b - 2 * c + 2 * tau2
    x, w = chi2(1)
    beta, best = (a - c) / M, a - (a - c) ** 2 / M
    return best + (w * M * x * (beta - a / np.maximum(M * x, a + b)) ** 2).sum(), best, c


def part_a():
    taus, bad, count = np.concatenate([[0], np.logspace(-5, 3, 33)]), 0, 0
    print('A  largest ratio over tau^2 (34 values), by correlation')
    rs = (0, .05, .1, .2, .3, .5, .7, .9, .99)
    print('     J ' + ''.join(f'{r:>7}' for r in rs))
    for J in (2, 3, 4, 5, 10, 30, 100, 300):
        row = []
        for r in rs:
            worst = 0
            for t in taus:
                m, b = equal(J, r, t)
                count += 1
                bad += m > max(J, 2 * b) * (1 + 1e-9) or m > (3 + r) * b
                worst = max(worst, m / b)
            row.append(worst)
        print(f'   {J:>3} ' + ''.join(f'{x:7.3f}' for x in row))
    print(f'   violations of max(own, 2 best) or 3 + r: {bad} of {count}')
    print('   negative correlation (outside the theorem), two cohorts: ' + ', '.join(
        f'r = {r}: {max(equal(2, r, t)[0] / equal(2, r, t)[1] for t in taus):.1f}' for r in (-.5, -.9, -.99)))


def part_cd(rng):
    bad = low = used = 0
    for _ in range(20000):
        b, r, t = 10 ** rng.uniform(-4, 4), rng.uniform(0, 1), 10 ** rng.uniform(-5, 4)
        m, best, c = two(1, b, r, t)
        if c <= 1:
            used += 1
            bad += m > max(1, 2 * best) * (1 + 1e-7)
        m, best, _ = two(1, b, 0, t)
        low += m / best < 1 + erfc(1) / 2 / (b + 2 * t) - 1e-7      # P(Z^2 >= 2) = erfc(1)
    print(f'C  random worlds with c <= v1: {used}, violations {bad}; lower bound at correlation 0: 20000 worlds, violations {low}')
    worst = (0,)
    for _ in range(20000):
        b, r, t = 10 ** rng.uniform(0, 4), rng.uniform(0, 1), 10 ** rng.uniform(-5, 4)
        m, best, c = two(1, b, r, t)
        if c > 1:
            worst = max(worst, (m / max(1, 2 * best), b, r, t))
    print('D  c > v1: largest error / max(v1, 2 best) found {:.3f} (v2/v1 {:.2f}, correlation {:.4f}, tau^2/v1 {:.1e})'.format(*worst))


def rare(v, p):
    """Centred two-point law with variance v: the large value has probability p. Skewness (1 - 2p)/sqrt(p(1 - p))."""
    return [(sqrt(v * (1 - p) / p), p), (-sqrt(v * p / (1 - p)), 1 - p)]


def enumerated(b, tau2, p1, p2):
    """Cohort 1 of two independent ones, noise variances 1 and b, levels +-sqrt(tau2): error of the fit and of the best rule."""
    err, h = 0, sqrt(tau2)
    for l1 in (-h, h):
        for l2 in (-h, h):
            for e1, q1 in rare(1, p1):
                for e2, q2 in rare(b, p2):
                    d = l1 + e1 - l2 - e2
                    err += q1 * q2 / 4 * (e1 - d / max(d * d, 1 + b)) ** 2
    return err, 1 - 1 / (1 + b + 2 * tau2)


def part_f():
    m, best = enumerated(.03, .27, .002, .02)
    print(f'F  v = (1, 0.03), tau^2 = 0.27, large value with probability 0.002 and 0.02: error {m:.3f}, best {best:.3f}, '
          f'max(own, 2 best) {max(1, 2 * best):.3f}, cap {(1 + sqrt(1 / 1.03)) ** 2:.3f}')
    print('   one claim law in both cohorts (skewness of the mean falls as 1/sqrt(volume)): largest error / max(own, 2 best) over a grid')
    for sk in (.5, 1, 2, 3, 5, 10, 20):
        p = lambda g: .5 * (1 - g / sqrt(4 + g * g))              # solves (1 - 2p)/sqrt(p(1 - p)) = g
        worst = max((enumerated(b, t, p(sk), p(sk * sqrt(b)))[0] / max(1, 2 - 2 / (1 + b + 2 * t)), b, t)
                    for b in np.logspace(-3, 2, 61) for t in np.logspace(-3, 2, 61))
        print('   skewness of cohort 1\'s mean {:>4}: {:.2f} (v2/v1 {:.3f}, tau^2/v1 {:.3f})'.format(sk, *worst))


if __name__ == '__main__':
    print('check: weights add to 1 within', max(abs(chi2(n)[1].sum() - 1) for n in (1, 2, 9, 99, 299)))
    part_a()
    print('B ', [round(float(equal(2, 0, t)[0] / equal(2, 0, t)[1]), 3) for t in (.05, .25, 1, 9)], 'at tau^2 =', (.05, .25, 1, 9))
    part_cd(np.random.default_rng(195))
    print('E  volume ratio: error over best at tau^2/v1 = 0, 0.01, 0.1, 1')
    for b in (.1, .01, .001):
        print(f'   {1 / b:>5.0f}: ' + ', '.join('{:.2f}'.format(two(1, b, 0, t)[0] / two(1, b, 0, t)[1]) for t in (0, .01, .1, 1)))
    part_f()
