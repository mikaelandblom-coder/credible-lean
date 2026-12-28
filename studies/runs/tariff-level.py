#!/usr/bin/env python3
"""S259: how far off is the tariff at the resting point of the loop GLM <-> credibility, and which rescaling repairs it?
EXPLORATION, one world, to see whether a by-hand formula is worth proving. Not a test, no claim rests on it.

By hand (first order in tau2): the loop's price is z*y + (1 - z)*m', and at its resting point m'/m = 1 - (p - 1)*tau2,
whatever z is. So the whole tariff is too low by about ONE factor, and
  (i)   scaling all PRICES to the total leaves a gap between classes with different z;
  (ii)  scaling the TARIFF so that the ratios average to one in the credibility weights, then credibility once, should not;
  (iii) the loop's extra squared error over the best rule's is about (1 - z)(p - 1)^2 tau2 of it.
World: crossed log-link tariff 3 x 4; 1500 entities per cell; factor A sets the size of the entities (median z 0.2, 0.5, 0.8;
  lognormal volumes, log-sd 1); level U gamma(1, tau2), ratio given U gamma with mean U, variance 1/W; kappa = 1/tau2 KNOWN.
Seen before: the table at the end of tariff-bus.out.txt (S258), which suggested the formula.
Printed for every p, tau2: all of them, none dropped. Run: python3 studies/runs/tariff-level.py   (numpy, under a minute)
"""
import numpy as np
rng = np.random.default_rng(259)
A, B = [a.ravel() for a in np.meshgrid(np.arange(3), np.arange(4), indexing='ij')]
A, B = np.repeat(A, 1500), np.repeat(B, 1500); n = len(A)
X = np.column_stack([A == a for a in range(3)] + [B == b for b in range(1, 4)]).astype(float)
true = np.exp(X @ np.array([0.0, 0.4, -0.3, 0.2, -0.5, 0.6]))


def glm(y, w, p, off, m):
    b = np.linalg.lstsq(X, np.log(m), rcond=None)[0]
    for _ in range(100):
        mu = np.exp(X @ b + off); W = w * mu ** (2 - p)
        s = np.linalg.solve(X.T @ (W[:, None] * X), X.T @ (W * (y / mu - 1))); b = b + np.clip(s, -1, 1)
        if np.abs(s).max() < 1e-11: break
    return np.exp(X @ b)


for p in (1.0, 1.5, 2.0):
    for t2 in (0.1, 0.25):
        kap = 1 / t2; z0 = np.array([0.2, 0.5, 0.8])[A]
        W = kap * z0 / (1 - z0) * np.exp(rng.normal(size=n)); w = W / true ** (2 - p)
        U = rng.gamma(1 / t2, t2, n); y = true * rng.gamma(U ** 2 * W, 1 / (U * W))
        cred = lambda m: (lambda V: V / (V + kap))(w * m ** (2 - p))
        price = lambda m: cred(m) * y + (1 - cred(m)) * m
        m = glm(y, w, p, 0 * y, np.full(n, y.mean())); k = 0
        for k in range(1, 3001):
            new = glm(y, w, p, np.log(price(m) / m), m); d = np.abs(new / m - 1).max(); m = new
            if d < 1e-8: break
        r = glm(y, w, p, 0 * y, m)
        for _ in range(200):
            q = glm(y, w * (1 - cred(r)), p, 0 * y, r); e = np.abs(q / r - 1).max(); r = q
            if e < 1e-9: break
        c = m * (cred(m) * y / m).sum() / cred(m).sum()
        T = (w * true * U).sum(); P = price(m)
        rules = [('loop', P), ('loop, prices to total', P * T / (w * P).sum()), ('loop, tariff rescaled', price(c)), ('refit w(1-z)', price(r))]
        best = price(true); z = cred(true); v = W / true ** 2          # squared error in units of the entity's own tariff
        g = lambda x, a: [(x[A == i]).sum() / (a[A == i]).sum() for i in range(3)]
        print('\np %.1f tau2 %.2f, loop rounds %d. Loop tariff / true tariff over the 12 cells: %.3f to %.3f (by hand %.3f); refit %.3f to %.3f'
              % (p, t2, k, (m / true).min(), (m / true).max(), 1 - (p - 1) * t2, (r / true).min(), (r / true).max()))
        E = lambda x: np.array(g(((x - true * U) / true) ** 2, np.ones(n)))
        for name, x in rules:
            d2 = [((x - true * U) ** 2 - (best - true * U) ** 2)[A == i] / true[A == i] ** 2 for i in range(3)]
            print('  %-22s premium/true by A (z .2 .5 .8): %s | extra error, %% of best: %s (se %s)' % (name,
                  ' '.join('%.3f' % q for q in g(w * x, w * true * U)), ' '.join('%5.1f' % (100 * d.mean() / b) for d, b in zip(d2, E(best))),
                  ' '.join('%.1f' % (100 * d.std() / len(d) ** .5 / b) for d, b in zip(d2, E(best)))))
        print('  by hand for the loop: %s' % ' '.join('%5.1f' % (100 * (p - 1) ** 2 * t2 * ((1 - z[A == i]) ** 2).mean() / (1 - z[A == i]).mean()) for i in range(3)))
