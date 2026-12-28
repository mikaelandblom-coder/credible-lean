#!/usr/bin/env python3
"""S260: is the loop's tariff "too low by one factor 1 - (p - 1)tau2"? Check of hand proofs, and a hunt for counterexamples.

PROTOCOL (committed before the first run; seen before: S258, S259, one favourable world each).
Notation: m true tariff, R = claims/(w m) with mean 1 and variance v, V = w m^(2-p), z = V/(V + kappa), c = fitted/true tariff,
  U^ = 1 + z(c)(R/c - 1). Loop: sum x z(c) U^^(1-p) (R/c - 1) = 0. Refit in weights w(1 - z): sum x z(c)(R/c - 1) = 0.
Question: which of these hold?
 A  one class, many entities, 1 < p <= 2, ANY law of R >= 0:  1 - v((1-z)^(1-p) - 1) <= c <= 1; equality below for p = 2 and
    R in {0, 1 + v}. 20,000 random discrete laws (2 to 5 points), z in (0.02, 0.98), p in (1, 2], laws with a positive bound only.
    AGAINST: one violation beyond 1e-7.
 B  size with gamma level and gamma ratio: c against 1 - (p-1)tau2; at z = 1 it should be exact. 400,000 draws, all cases printed.
    AGAINST "about one factor": c varies with z by more than a third of the first-order loss.
 C  2 x 2 crossed tariff, tau2 0.4 in one cell and 0.02 in the others: loop, loop with rescaled tariff, refit. EXPECT a cell above 1
    for the loop, and that rescaling the tariff does NOT repair the relativities; the refit gives 1 in all cells.
 D  the same with equal tau2 but the variance power fitted wrong (true 1.5, fitted 2 and the reverse), volumes differing by cell.
 E  entities with rows in two classes (half of their volume each, or 0.9/0.1): loop, refit w(1-z), refit with U^ ("loop with GLM
    weights times U^^(p-1)"). 200,000 entities.
 F  finite samples: 3 x 4 crossed tariff, n = 3, 10, 50 entities per cell, 5 years, sigma2 and tau2 estimated anew in every round
    (Buhlmann-Straub around the ratios' own mean, tau2 cut at 1e-4), p = 1.5 and 2, tau2 = 0.1 and 0.25, 200 replications each.
    PRIMARY SCORE: squared error of the price in units of the entity's true tariff, summed over entities, in % of the best rule's
    (true tariff and kappa), minus 100. COMPARISONS, paired by replication: refit - loop; refit - loop with rescaled tariff;
    refit - loop with prices scaled to the total. AGAINST the refit: a difference >= 0, or within 2 standard errors of 0, at n = 50.
    Runs that do not converge in 500 rounds are counted and kept.
All cases are printed. Run: python3 studies/runs/tariff-factor.py   (numpy; some minutes)
"""
import numpy as np
rng = np.random.default_rng(260)

def brentq(f, a, b, args=()):                            # bisection; f(a) and f(b) must differ in sign
    fa = f(a, *args); assert fa * f(b, *args) <= 0, 'no sign change'
    for _ in range(60):
        h = (a + b) / 2
        if f(h, *args) * fa > 0: a = h
        else: b = h
    return (a + b) / 2

def Z(c, z0, p): r = z0 / (1 - z0) * c ** (2 - p); return r / (1 + r)
def G(c, R, q, z0, p):                                   # one entity type's part of the loop's equation
    z = Z(c, z0, p) if z0 < 1 else 1.0
    return z * (q * (1 + z * (R / c - 1)) ** (1 - p) * (R / c - 1)).sum()
def H(c, R, q, z0, p): return Z(c, z0, p) * ((q * R).sum() / c - 1)

print('A. bound for any law'); bad = 0; tight = 9; done = 0
while done < 20000:
    k = rng.integers(2, 6); R = rng.gamma(rng.choice([.1, 1, 10]), size=k) * (rng.random(k) < .8); q = rng.dirichlet(np.ones(k))
    if (q * R).sum() < 1e-6: continue
    R = R / (q * R).sum(); v = (q * (R - 1) ** 2).sum(); z, p = rng.uniform(.02, .98), rng.uniform(1.01, 2)
    if rng.random() < .2: p = 2.0
    lo = 1 - v * ((1 - z) ** (1 - p) - 1)
    if lo <= .01 or v < 1e-6: continue
    done += 1
    gl, gh = G(lo - 1e-7, R, q, z, p), G(1 + 1e-7, R, q, z, p); bad += not (gl > 0 > gh)
    if gl > 0 > gh: tight = min(tight, (brentq(G, lo - 1e-7, 1 + 1e-7, args=(R, q, z, p)) - lo) / (1 - lo))
print('  %d laws, violations %d, smallest (c - bound)/(1 - bound) %.4f' % (done, bad, tight))
for p in (1.2, 1.5, 2.0):
    for z, t2 in ((.2, .1), (.5, .1), (.8, .1), (.5, .25)):
        v = t2 / z; R = np.array([0, 1 + v]); q = np.array([v, 1]) / (1 + v); lo = 1 - v * ((1 - z) ** (1 - p) - 1)
        print('  worst law p %.1f z %.1f tau2 %.2f: bound %.4f, root %.4f, first order %.4f' % (p, z, t2, lo, brentq(G, .01, 1, args=(R, q, z, p)), 1 - (p - 1) * t2))

print('B. gamma level and ratio: c by z (0.05 .2 .5 .8 .95 1), first order last')
def draw(z, t2, n):                                      # Var R = tau2/z; ratio given level: gamma, variance proportional to U^2
    U = rng.gamma(1 / t2, t2, n)
    if z == 1: return U
    s = t2 * (1 - z) / z / (1 + t2); return U * rng.gamma(1 / s, s, n)
for p in (1.2, 1.5, 2.0):
    for t2 in (.05, .1, .25, .5):
        out = []
        for z in (.05, .2, .5, .8, .95, 1):
            R = np.maximum(draw(z, t2, 400000), 1e-300); R /= R.mean(); q = np.full(len(R), 1 / len(R))
            out.append(brentq(G, .02, 1, args=(R, q, z, p)))
        print('  p %.1f tau2 %.2f: %s | %.3f' % (p, t2, ' '.join('%.3f' % c for c in out), 1 - (p - 1) * t2))

X4 = np.array([[1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]], float)
def solve(F, laws, zs, p):
    f = lambda b: sum(X4[i] * F(np.exp(X4[i] @ b), *laws[i], zs[i], p) for i in range(4))
    b = np.zeros(3)
    for _ in range(60):                                  # Newton, numerical derivative, steps halved until the equation improves
        f0 = f(b); J = np.column_stack([(f(b + 1e-6 * e) - f(b - 1e-6 * e)) / 2e-6 for e in np.eye(3)]); d = np.linalg.solve(J, -f0)
        while np.abs(f(b + d)).max() > np.abs(f0).max() and np.abs(d).max() > 1e-12: d = d / 2
        b = b + d
        if np.abs(d).max() < 1e-11: break
    assert np.abs(f(b)).max() < 1e-8; return np.exp(X4 @ b)
def rescale(c, laws, zs, p): f = lambda a: sum(H(a * c[i], *laws[i], zs[i], p) for i in range(4)); return c * brentq(f, .1, 10)
def law(z, t2, n=20000): R = draw(z, t2, n); R = np.maximum(R, 1e-300) / R.mean(); return R, np.full(n, 1 / n)
def show(name, laws, zs, p):
    c = solve(G, laws, zs, p); print('  %s\n    loop %s | tariff rescaled %s | refit %s' % (name, c.round(3), rescale(c, laws, zs, p).round(3), solve(H, laws, zs, p).round(3)))
print('C. 2 x 2, tau2 0.4 in cell 1, 0.02 elsewhere (kappa right in each cell / one kappa for all)')
for p in (1.5, 2.0):
    t = [.4, .02, .02, .02]; show('p %.1f, z 0.5' % p, [law(.5, a) for a in t], [.5] * 4, p)
    show('p %.1f, one kappa' % p, [law(a / (a + .02), a) for a in t], [.5] * 4, p)
print('D. wrong variance power, tau2 0.2 everywhere, tariff 1 2 4 8, volumes 1 1 1 1')
m = np.array([1, 2, 4, 8.])
for pt, pf in ((1.5, 2.0), (2.0, 1.5), (1.5, 1.5)):
    zt = 1 / (1 + m ** (pt - 2)); zf = 1 / (1 + m ** (pf - 2))
    show('true %.1f fitted %.1f' % (pt, pf), [law(z, .2) for z in zt], zf, pf)

print('E. entities with rows in two classes, tau2 0.2, z 0.5')
def glm(X, y, w, p, off, b):
    for _ in range(100):
        mu = np.exp(X @ b + off); W = w * mu ** (2 - p)
        s = np.linalg.solve(X.T @ (W[:, None] * X), X.T @ (W * (y / mu - 1))); b = b + np.clip(s, -1, 1)
        if np.abs(s).max() < 1e-10: break
    return b
n = 200000; t2 = .2
for p in (1.5, 2.0):
    for sh in (.5, .9):
        U = rng.gamma(1 / t2, t2, n); V = np.stack([np.full(n, sh), np.full(n, 1 - sh)]) / t2      # total volume 1/tau2, sigma2 = 1, z = 0.5
        a = V * U * U / (U ** p); y = rng.gamma(a, U / a); id = np.tile(np.arange(n), 2); y = y.ravel(); w = V.ravel()
        X = np.repeat(np.eye(2), n, axis=0); res = []
        for kind in range(3):
            b = np.zeros(2)
            for _ in range(500):
                mm = np.exp(X @ b); vv = w * mm ** (2 - p); S = np.bincount(id, vv); z = S / (S + 1 / t2)
                Uh = z * np.bincount(id, vv * y / mm) / S + 1 - z
                nb = glm(X, y, w * (1 - z)[id], p, 0, b) if kind == 1 else glm(X, y, w * (Uh[id] ** (p - 1) if kind == 2 else 1), p, np.log(Uh)[id], b)
                d = np.abs(nb - b).max(); b = nb
                if d < 1e-8: break
            res.append(np.exp(b).round(3))
        print('  p %.1f shares %.1f: loop %s, refit w(1-z) %s, loop with weights U^(p-1) %s, first order %.3f' % (p, sh, *res, 1 - (p - 1) * t2))

print('F. finite samples, sigma2 and tau2 estimated in every round. Mean fitted/true tariff; extra error in % of the best rule (se); differences (se)')
A, B = [a.ravel() for a in np.meshgrid(np.arange(3), np.arange(4), indexing='ij')]; T = 5
def var(m, y, w, p):                                     # y, w: entities x years
    V = w * m[:, None] ** (2 - p); r = y / m[:, None]; S = V.sum(1); rb = (V * r).sum(1) / S; J = len(m)
    s2 = (V * (r - rb[:, None]) ** 2).sum() / (J * (T - 1)); mu = (S * rb).sum() / S.sum()
    t = ((S * (rb - mu) ** 2).sum() - (J - 1) * s2) / (S.sum() - (S ** 2).sum() / S.sum()); return S / (S + s2 / max(t, 1e-4)), rb
for p in (1.5, 2.0):
    for t2 in (.1, .25):
        for nn in (3, 10, 50):
            a, bb = np.repeat(A, nn), np.repeat(B, nn); J = len(a); fail = np.zeros(2, int); E = []; L = []
            X = np.column_stack([a == i for i in range(3)] + [bb == i for i in range(1, 4)]).astype(float)
            true = np.exp(X @ np.array([0, .4, -.3, .2, -.5, .6]))
            for rep in range(200):
                Vt = (1 / t2) * np.array([.25, 1, 4])[a] * np.exp(rng.normal(size=J)) / T; w = np.repeat((Vt / true ** (2 - p))[:, None], T, 1)
                U = rng.gamma(1 / t2, t2, J); sh = Vt * U ** (2 - p); y = np.maximum(true[:, None] * rng.gamma(np.repeat(sh[:, None], T, 1), (U / sh)[:, None]), 1e-12)
                wt = w.sum(1); yb = y.mean(1); b0 = glm(X, yb, wt, p, 0, np.linalg.lstsq(X, np.full(J, np.log(yb.mean())), rcond=None)[0]); fit = []
                for kind in range(2):
                    b = b0
                    for k in range(500):
                        m_ = np.exp(X @ b); z, rb = var(m_, y, w, p)
                        nb = glm(X, yb, wt * (1 - z), p, 0, b) if kind else glm(X, yb, wt, p, np.log(z * rb + 1 - z), b)
                        d = np.abs(nb - b).max(); b = nb
                        if d < 1e-7: break
                    else: fail[kind] += 1
                    fit.append(np.exp(X @ b))
                price = lambda m_: (lambda q: q[0] * yb + (1 - q[0]) * m_)(var(m_, y, w, p))
                l, r = fit; z, rb = var(l, y, w, p); P = price(l)
                z0 = wt * true ** (2 - p); z0 = z0 / (z0 + 1 / t2); best = z0 * yb + (1 - z0) * true
                e = lambda P_: (((P_ - true * U) / true) ** 2).sum()
                E.append([e(best), e(P), e(P * (wt * yb).sum() / (wt * P).sum()), e(price(l * (z * rb).sum() / z.sum())), e(price(r))]); L.append([(l / true).mean(), (r / true).mean()])
            E = np.array(E); base = E[:, 0].mean(); D = 100 * (E[:, 1:] - E[:, :1]) / base; se = lambda x: x.std(ddof=1) / len(x) ** .5
            print('  p %.1f tau2 %.2f n %2d: tariff loop %.3f refit %.3f | loop %.1f (%.1f), prices scaled %.1f (%.1f), tariff scaled %.1f (%.1f), refit %.1f (%.1f) | refit minus loop %.2f (%.2f), minus prices scaled %.2f (%.2f), minus tariff scaled %.2f (%.2f) | not converged %d %d'
                  % (p, t2, nn, *np.mean(L, 0), *[f(D[:, i]) for i in range(4) for f in (np.mean, se)], *[f(D[:, 3] - D[:, i]) for i in (0, 1, 2) for f in (np.mean, se)], *fail), flush=True)
