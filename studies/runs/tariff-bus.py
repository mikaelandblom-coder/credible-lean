#!/usr/bin/env python3
"""S258: can the Swedish bus data carry an article on credibility on a GLM tariff? EXPLORATION, not a test.

Data: `swbusscase` of the R package CASdatasets (GPL >= 2; github.com/dutangc/CASdatasets, commit a609b07), the
`busscase.txt` of Ohlsson & Johansson (2010, section 4.5): one row per company x area x bus age class, 1990-98 summed.
Not in this repo. To get it as csv:
  data/swbusscase.rda -> python: pyreadr.read_r(f)['swbusscase'].to_csv('bus.csv', index=False)
Put it at studies/data/swbus/bus.csv (gitignored).
Run: python3 studies/runs/tariff-bus.py      (numpy only, about ten seconds)

Seen before this was written: counts, exposure, cost and mean severity by area and by age class; that 281 cells have
claims but a cost of zero or less; the six companies with most claims. Every variant below is printed, none dropped.
  entity   company x area (so area is constant within an entity; bus age is not)
  target   frequency  p = 1    w = days/365, all cells
           pure       p = 1.5  w = days/365, all cells, negative cost set to 0
           severity   p = 2    w = claims, cells with cost > 0 only (a gamma GLM needs y > 0)
  tariff   area; area + age (log link)
  loop     Ohlsson (2008): GLM with offset log U, then sigma2, tau2, U = z*ratio + 1 - z; until U settles
  repair   GLM without offset in the weights w*(1 - z), z from the same kind of variance estimates (Finding 151 (d))
  sigma2   within entity, over its age cells; tau2 = (sum W(R - 1)^2 - J*sigma2)/sum W, 0 if negative
Added after the first run (post hoc): the first GLM alone ("GLM"), the same without company N145 (27 % of all claims), the
  fixed-kappa checks and the first-order size at the end; rounds capped at 2000, first 20000 (one repair never settles).
Printed: premium/claims per area, as is and after scaling to the total; tau2 on the first GLM's residuals, by
Buhlmann-Straub's form and by the leverage form (Finding 138).
"""
import csv, os
import numpy as np

rows = list(csv.DictReader(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../data/swbus/bus.csv'))))
N = np.array([float(r['ClaimNb']) for r in rows])
S = np.array([float(r['AggClaim']) if r['AggClaim'] not in ('', 'NA') else 0.0 for r in rows])
E = np.array([float(r['Exposure']) for r in rows]) / 365
AREA = np.array([r['Area'] for r in rows]); AGE = np.array([r['BusAgeClass'] for r in rows])
ENT = np.array([r['IDpol'] + '|' + r['Area'] for r in rows]); areas = sorted(set(AREA))
print('rows %d, companies %d, companies x area %d, claims %d, cost %.0f, bus-years %.0f'
      % (len(rows), len({r['IDpol'] for r in rows}), len(set(ENT)), N.sum(), S.sum(), E.sum()))
print('cells with claims and cost <= 0: %d (%d claims); cost < 0: %d'
      % (((N > 0) & (S <= 0)).sum(), N[(N > 0) & (S <= 0)].sum(), (S < 0).sum()))
for i, a in enumerate(areas):
    print('  area %d  companies %3d  %s' % (i + 1, len(set(ENT[AREA == a])), a))


def glm(X, y, w, p, off):
    """Score sum w mu^(1-p) (y - mu) x = 0, mu = exp(Xb + off); Fisher scoring."""
    mu = np.full(len(y), (w * y).sum() / w.sum())
    b = np.linalg.lstsq(X, np.log(mu) - off, rcond=None)[0]
    for _ in range(500):
        mu = np.exp(X @ b + off); W = w * mu ** (2 - p)
        step = np.linalg.solve(X.T @ (W[:, None] * X), X.T @ (W * (y / mu - 1)))
        b = b + np.clip(step, -1, 1)
        if np.abs(step).max() < 1e-12: return np.exp(X @ b), True
    return np.exp(X @ b), False


def variances(m, y, w, p, g, J):
    W = w * m ** (2 - p); R = y / m
    Wj = np.bincount(g, W, J); Rj = np.bincount(g, W * R, J) / Wj
    s2 = (W * (R - Rj[g]) ** 2).sum() / (len(y) - J)
    t2 = ((Wj * (Rj - 1) ** 2).sum() - J * s2) / Wj.sum()
    return Wj, Rj, s2, t2


def cred(Wj, Rj, s2, t2):
    z = Wj / (Wj + s2 / t2) if t2 > 0 else 0 * Wj
    return z, z * Rj + 1 - z


def run(name, tariff, keep, y, w, p):
    y, w, ar, ag = y[keep], w[keep], AREA[keep], AGE[keep]
    _, g = np.unique(ENT[keep], return_inverse=True); J = g.max() + 1
    X = np.column_stack([(ar == a) * 1.0 for a in areas] + ([(ag == c) * 1.0 for c in sorted(set(AGE))[:-1]] if tariff == 'area+age' else []))
    zero = np.zeros(len(y)); ok = True
    print('\n%s, tariff %s, p = %g: %d cells, %d entities' % (name, tariff, p, len(y), J))
    m, _ = glm(X, y, w, p, zero)
    Wj, Rj, s2, t2 = variances(m, y, w, p, g, J)
    # Buhlmann-Straub's own form against the leverage form, on the first GLM's residual ratios
    Q = X.shape[1]; bs = ((Wj * (Rj - 1) ** 2).sum() - (J - 1) * s2) / (Wj.sum() - (Wj ** 2).sum() / Wj.sum())
    Xe = np.array([X[g == j].T @ (w * m ** (2 - p))[g == j] / Wj[j] for j in range(J)])
    h = Wj * np.einsum('ij,jk,ik->i', Xe, np.linalg.pinv(Xe.T @ (Wj[:, None] * Xe)), Xe)
    lev = ((Wj * (Rj - 1) ** 2).sum() - (J - Q) * s2) / (Wj * (1 - h)).sum()
    print('  first GLM: sigma2 %.4g, tau2 BS %.4f, leverage %.4f%s' % (s2, bs, lev, '' if tariff == 'area' else ' (approximate: cells of an entity differ in age)'))

    def show(label, m, U, z, rounds):
        prem = w * m * U[g]; r = np.array([prem[ar == a].sum() / (w * y)[ar == a].sum() for a in areas]); tot = prem.sum() / (w * y).sum()
        print('  %-6s rounds %5s  total %.3f | per area %s | scaled %s | range %.3f' % (label, rounds, tot,
              ' '.join('%.3f' % x for x in r), ' '.join('%.3f' % x for x in r / tot), (r.max() - r.min()) / tot))
        return prem / tot
    show('GLM', m, np.ones(J), None, 0)
    U = np.ones(J); rounds = 0
    for rounds in range(1, 2001):
        m, ok = glm(X, y, w, p, np.log(U[g]))
        if not ok: break
        Wj, Rj, s2, t2 = variances(m, y, w, p, g, J); z, V = cred(Wj, Rj, s2, t2)
        d = np.abs(V - U).max(); U = np.maximum(V, 1e-12)
        if d < 1e-9: break
    print('  loop: sigma2 %.4g, tau2 %.4f, z median %.2f, z largest %.2f, GLM converged %s' % (s2, t2, np.median(z), z.max(), ok))
    A = show('loop', m, U, z, rounds)
    m, _ = glm(X, y, w, p, zero); z = np.zeros(J)
    for rounds in range(1, 2001):
        Wj, Rj, s2, t2 = variances(m, y, w, p, g, J); z2, U = cred(Wj, Rj, s2, t2)
        d = np.abs(z2 - z).max(); z = z2
        if d < 1e-10: break
        m, ok = glm(X, y, w * (1 - z[g]), p, zero)
        if not ok: break
    print('  repair: sigma2 %.4g, tau2 %.4f, z median %.2f, z largest %.2f, GLM converged %s' % (s2, t2, np.median(z), z.max(), ok))
    B = show('repair', m, U, z, rounds)
    d = np.array([A[ar == a].sum() / B[ar == a].sum() for a in areas])
    print('  loop/repair premium per area, both scaled to the total: ' + ' '.join('%.3f' % x for x in d))


every = np.ones(len(rows), bool); big = np.array([r['IDpol'] == 'N145' for r in rows])
for keep, txt in ((every, 'ALL COMPANIES'), (~big, 'WITHOUT N145 (post hoc)')):
    print('\n=========== ' + txt)
    for t in ('area', 'area+age'):
        run('frequency', t, keep, N / E, E, 1.0)
        run('pure', t, keep, np.maximum(S, 0) / E, E, 1.5)
        run('severity', t, keep & (S > 0), S / np.maximum(N, 1), N, 2.0)

print('\n=========== FIXED KAPPA, frequency, area + age (post hoc): is the loop one negative binomial GLM?')
X = np.column_stack([(AREA == a) * 1.0 for a in areas] + [(AGE == c) * 1.0 for c in sorted(set(AGE))[:-1]])
_, g = np.unique(ENT, return_inverse=True); J = g.max() + 1; y = N / E; Yj = np.bincount(g, N, J)
for kap in (0.5, 2.0, 10.0):
    U = np.ones(J)
    for k in range(5000):
        m, _ = glm(X, y, E, 1.0, np.log(U[g])); V = (Yj + kap) / (np.bincount(g, E * m, J) + kap)
        d = np.abs(V - U).max(); U = V
        if d < 1e-11: break
    # score of the shared-level likelihood sum_j [sum_t N log m - (Y_j + kappa) log(M_j + kappa)] at the loop's limit
    shared = np.abs(X.T @ (N - E * m * U[g])).max()
    mm = m.copy()
    for _ in range(500): mm = glm(X, y, E * kap / (E * mm + kap), 1.0, np.zeros(len(y)))[0]      # NB GLM, one level per cell
    print('  kappa %4g: rounds %d, score of the shared-level likelihood %.1e, cell-wise NB GLM / loop tariff: %.3f to %.3f'
          % (kap, k + 1, shared, (mm / m).min(), (mm / m).max()))

print('\n=========== SIZE (post hoc, by hand): premium/claims of one class of equal entities, against 1 - (p - 1)(1 - z) tau2')
print('  population equation, ratio R gamma with mean 1 and variance tau2/z, z held fixed (1e6 quantiles)')
rng = np.random.default_rng(2026)
for p in (1.5, 2.0):
    for t2 in (0.05, 0.1, 0.25):
        out = []
        for z in (0.2, 0.5, 0.8):
            R0 = rng.gamma(z / t2, t2 / z, 1000000); c = 1.0
            for _ in range(300):                                     # c = fitted level / true level
                U = z * R0 / c + 1 - z; new = (U ** (1 - p) * R0).mean() / (U ** (2 - p)).mean()
                if abs(new - c) < 1e-10: break
                c = new
            out.append('z %.1f: %.3f (%.3f)' % (z, c * (z * R0.mean() / c + 1 - z) / R0.mean(), 1 - (p - 1) * (1 - z) * t2))
        print('  p %.1f tau2 %.2f  ' % (p, t2) + '   '.join(out))
