"""S224: every printed number of article 10 that is not in the output of S218 or S220-S223. No simulation: closed forms and quadrature.
Run: python3 studies/runs/article10-numbers.py   (needs numpy, scipy; output article10-numbers.out.txt)
"""
import os
import numpy as np
from scipy import stats, integrate, optimize

HERE = os.path.dirname(os.path.abspath(__file__))
out = []
def P(s=''):
    out.append(s); print(s)

lost = lambda z, r: (((1 - z) * (1 / r - 1) / (1 + z * (1 / r - 1))) ** 2, (z * (1 / r - 1) / (1 + z * (1 / r - 1))) ** 2)

P('TABLE 1. Share of the gain lost (%) by a wrong k: over the average / over own experience')
rs = (1/4, 1/2, 2/3, 1/1.25, 1.25, 1.5, 2, 4)
zs = (.05, .1, .3, .5, .7, .9, .95)
P('z      ' + ''.join(f'{"r=%.4g" % r:>18s}' for r in rs))
for z in zs:
    P(f'{z:<7}' + ''.join(f'{100*lost(z, r)[0]:9.2f}/{100*lost(z, r)[1]:8.2f}' for r in rs))
P('bounds ' + ''.join(f'{100*(1/r-1)**2:9.2f}/{100*(r-1)**2:8.2f}' for r in rs))
P('against the best error (r-1)^2/(4r), %: ' + ', '.join(f'r={r:.4g}: {100*(r-1)**2/4/r:.3f}' for r in rs))
P('z = 1/2: ((r-1)/(r+1))^2, %: ' + ', '.join(f'r={r:.4g}: {100*((r-1)/(r+1))**2:.3f}' for r in rs))


def balanced(J, z, T):
    """Share lost over the average and over own experience, balanced normal, k fitted (B-S, truncated), average estimated."""
    m, n, d = J - 1, J * (T - 1), (1 - z) / z
    c = (1 + d) / d
    # F = c * [chi2_{J+1}/(J-1)] / [chi2_n/n]; zhat = max(0, 1 - 1/F)
    law = stats.f(J + 1, n)                                  # [chi2_{J+1}/(J+1)]/[chi2_n/n]
    s = c * (J + 1) / (J - 1)
    zh = lambda x: max(0.0, 1 - 1 / (s * x))
    a = 1 / s
    f = lambda g: g(0.0) * law.cdf(a) + sum(integrate.quad(lambda x: g(zh(x)) * law.pdf(x), lo, hi, limit=400)[0] for lo, hi in ((a, 2 * a), (2 * a, 10 * a), (10 * a, np.inf)))
    return f(lambda y: (1 - y / z) ** 2), f(lambda y: (1 - (1 - y) / (1 - z)) ** 2)


for T in (5, 3):
    P(f'\nTABLE 2. k fitted on the same balanced normal data, {T} periods: share lost (%), exact; over the average / over own experience; in brackets first order 2(1-z)^2/((J-1)z^2) / 2/(J-1)')
    P('J    ' + ''.join(f'{"z=%.1f" % z:>18s}' for z in (.1, .2, .3, .5, .7, .9)) + '   [first order]')
    for J in (6, 10, 20, 40, 100):
        v = [balanced(J, z, T) for z in (.1, .2, .3, .5, .7, .9)]
        P(f'{J:<5d}' + ''.join(f'{100*a:10.2f}/{100*b:7.2f}' for a, b in v) + '   [' + ' '.join(f'{200*(1-z)**2/(J-1)/z**2:.1f}' for z in (.1, .2, .3, .5, .7, .9)) + f' / {200/(J-1):.2f}]')
P('\nSmallest J with at most 25 % lost over the average, five periods: ' + ', '.join(f'z={z}: {next(J for J in range(4, 3000) if balanced(J, z, 5)[0] <= .25)}' for z in (.2, .3, .5, .7)))
P('Border z above which the balanced fit beats the average (T = 5; article 2 has 0.30, 0.25 for the truncated fit at J = 6, 10): ' + ', '.join(
    f'J={J}: {optimize.brentq(lambda z: balanced(J, z, 5)[0] - 1, .02, .9):.4f}' for J in (6, 10, 30)))

P('\nA RANGE FOR k. k in [k1, k2] = [1, R], one cohort of volume w: is there one k_hat safe against both simple rates? needs z(k1) - z(k2) <= 1/2')
for R in (4, 8.9, 9, 9.1, 16):
    w = np.geomspace(.01, 100 * R, 200001); gap = w / (w + 1) - w / (w + R)
    P(f'  R={R}: widest range of z {gap.max():.5f} at w={w[gap.argmax()]:.3f} (sqrt R = {R**.5:.3f}); (sqrt R - 1)/(sqrt R + 1) = {(R**.5-1)/(R**.5+1):.5f}')
P('  worst share lost, all volumes: arithmetic mean against the average (or harmonic against own experience) ((R-1)/(R+1))^2, geometric mean against both (sqrt R - 1)^2')
for R in (1.5, 2, 3, 4, 6, 10, 23):
    P(f'  R={R}: {100*((R-1)/(R+1))**2:.1f} %, {100*(R**.5-1)**2:.1f} %')

P('\nINTRODUCTION. Twenty cohorts, five years, z = 1/2')
a = balanced(20, .5, 5)
P(f'  fitted: {100*a[0]:.2f} % over the average, {100*a[1]:.2f} % over own experience; k wrong by a factor two: {100*lost(.5, 2)[0]:.2f} %, four: {100*lost(.5, 4)[0]:.2f} %')

P('\nA MOVING LEVEL. Scored level = correlation rho with the fitted one: best factor rho z. Share lost by the unmoved rule (known mean) over the average ((1-rho)/rho)^2, over own experience ((1-rho) z/(1-rho z))^2')
for rho in (.9, .8, .7, .5):
    P(f'  rho={rho}: {100*((1-rho)/rho)**2:.1f} %; z=.5: {100*((1-rho)*.5/(1-rho*.5))**2:.1f} %, z=.9: {100*((1-rho)*.9/(1-rho*.9))**2:.1f} %; right k over the fitted one at z=.5: {((1/(rho*.5))-1)/1:.3f}')

P('\nINTRODUCTION, Schedule P commercial auto (S220): k_hat 15280, bootstrap 95 % for k_hat 0.553 to 1.963 times that; a company of median volume 26560. If k is at the other end while k_hat is used:')
kh, w = 15280., 26560.
for f in (.553, 1.963, .5, 2):
    k = f * kh; z, zh = w / (w + k), w / (w + kh)
    P(f'  k = {k:.0f}: right factor {z:.3f}, used {zh:.3f}; share lost {100*(1-zh/z)**2:.1f} % over the average, {100*(1-(1-zh)/(1-z))**2:.1f} % over own experience')

P('\nONE COHORT IN A PORTFOLIO, exact share lost (average estimated, equation of Theorem 3.1) against the formula at the cohort\'s own factor. Independent cohorts, volumes 1:30 on a log scale, median cohort z = 0.5')
def rule(v, r, k=1.):
    """Prediction matrix of the rule with constant r k for noise variances k v (level variance 1): credibility with its own weighted average."""
    J = len(v)
    if r == 0: return np.eye(J)
    if np.isinf(r): return np.tile((1 / v) / (1 / v).sum(), (J, 1))
    z = 1 / (1 + r * k * v)
    return np.diag(z) + np.outer(1 - z, z / z.sum())
def errs(v, r, a):
    A = a @ rule(v, r)
    return ((A - a) ** 2).sum() + (A ** 2 * v).sum()
for J in (3, 5, 10, 20, 100):
    v = np.exp(np.linspace(np.log(30) / 2, -np.log(30) / 2, J))
    N = np.linalg.svd(np.ones((1, J)))[2][1:].T
    d = np.sort(np.linalg.eigvalsh(N.T @ np.diag(v) @ N)); vs = np.sort(v)
    P(f'  J={J}: canonical factors between neighbouring cohort factors: {bool(np.all(vs[:-1] <= d + 1e-12) and np.all(d <= vs[1:] + 1e-12))}')
    for r in (.25, .5, 2, 4):
        worst = [0, 0]; row = []
        for j in range(J):
            a = np.eye(J)[j]; e = {x: errs(v, x, a) for x in (0, r, 1, np.inf)}
            ex = ((e[r] - e[1]) / (e[np.inf] - e[1]), (e[r] - e[1]) / (e[0] - e[1])); ap = lost(1 / (1 + v[j]), r)
            for i in (0, 1): worst[i] = max(worst[i], abs(ex[i] - ap[i]))
            if j in (0, J // 2, J - 1): row.append(f'z={1/(1+v[j]):.2f}: {100*ex[0]:.1f}/{100*ex[1]:.1f} (formula {100*ap[0]:.1f}/{100*ap[1]:.1f})')
        P(f'    r={r}: ' + '; '.join(row) + f'; largest difference over all cohorts {100*worst[0]:.1f} and {100*worst[1]:.1f} points')

P('\nA WRONG NOISE PATTERN. n = 3, level variances 1, noise 1, 2, 3, worked with 3, 1, 1; target with weights proportional to 1/noise: average with the right weights against the rule')
v, vh, a = np.array([1., 2, 3]), np.array([3., 1, 1]), 1 / np.array([1., 2, 3])
B = lambda x: ((a @ x - a) ** 2).sum() + ((a @ x) ** 2 * v).sum()
P(f'  average {B(rule(v, np.inf)):.4f}, best {B(rule(v, 1)):.4f}, rule with the wrong pattern {B(rule(vh, 1)):.4f}; own {B(np.eye(3)):.4f}')

P('\nONE k FOR ALL SIZES (S218, Schedule P workers\' compensation, 83 companies): medians of the smallest third, factor used 0.064, right 0.572')
P(f'  share lost over the average {100*(1-.064/.572)**2:.0f} %, over own experience {100*(1-(1-.064)/(1-.572))**2:.0f} %')

P('\nA MOVING LEVEL. The right constant is k/rho + w (1-rho)/rho for volume w. rho = 0.8: ' + ', '.join(f'w={x}k: {1/.8 + x*.25:.2f} k' for x in (.5, 1, 4)))

P('\nCORRELATED NOISE. Ten cohorts of equal volume, level variance 1, noise variance 1 each (own factor 0.5); a storm shared by cohorts 1-5 makes 0.4 of their noise common. Average estimated; "average" = generalized least squares average with the noise pattern, which is NOT the volume-weighted one here')
def general(L, V, a, r):
    """Error of target a under the rule with k off by the factor r (any patterns, one unknown mean)."""
    J = len(a); N = np.linalg.svd(np.ones((1, J)))[2][1:].T
    A = np.eye(J) if r == 0 else np.eye(J) - (V @ N @ np.linalg.inv(N.T @ V @ N) @ N.T if np.isinf(r) else r * V @ N @ np.linalg.inv(N.T @ (L + r * V) @ N) @ N.T)
    b = A.T @ a
    return (b - a) @ L @ (b - a) + b @ V @ b
J = 10; g = np.r_[np.ones(5), np.zeros(5)]; V = np.eye(J) - .4 * np.diag(g) + .4 * np.outer(g, g); L = np.eye(J)
N = np.linalg.svd(np.ones((1, J)))[2][1:].T
P('  canonical factors: ' + ', '.join(f'{1/(1+x):.3f}' for x in np.linalg.eigvalsh(N.T @ V @ N)))
one = np.eye(J)
plain = lambda a: (lambda b: (b - a) @ L @ (b - a) + b @ V @ b)(np.full(J, a.sum() / J))   # the plain (volume-weighted) average, equal volumes
for name, a in (('cohort 1 (storm)', one[0]), ('cohort 6 (no storm)', one[5]), ('mean of cohorts 1-5', g / 5), ('cohort 1 minus cohort 2', one[0] - one[1])):
    e = {r: general(L, V, a, r) for r in (0, .5, 1, 2, np.inf)}
    zt = (a @ L @ a) / (a @ (L + V) @ a)
    P(f'  {name}, own factor {zt:.3f}: ' + '; '.join(f'r={r}: {100*(e[r]-e[1])/(e[np.inf]-e[1]):.1f} / {100*(e[r]-e[1])/(e[0]-e[1]):.1f} (formula at the own factor {100*lost(zt, r)[0]:.1f} / {100*lost(zt, r)[1]:.1f})' for r in (.5, 2)) + f'   (errors: own {e[0]:.3f}, best {e[1]:.3f}, average weighted by the noise pattern {e[np.inf]:.4f}, plain average {plain(a):.4f}; r=0.5 {e[.5]:.4f}, best {e[1]:.4f}, r=2 {e[2]:.4f}; share lost against the plain average: ' + (', '.join(f'r={r}: {100*(e[r]-e[1])/(plain(a)-e[1]):.0f} %' for r in (.5, 2))) + ')')

P('\nA WORKED EXAMPLE. k_hat = 10 with sigma^2 = 1000 held fixed (level sd 10 points at k_hat); k at one end of 4 to 30, tau^2 = sigma^2/k. Known mean. Root mean squared errors in points')
for w in (2., 10., 60.):
    zh = w / (w + 10)
    for k in (4., 30.):
        t2 = 1000 / k; z = w / (w + k); ex = (zh - z) ** 2 / z
        P(f'  w={w:.0f}: used {zh:.3f}, right {z:.3f} (k={k:.0f}): share lost {100*(1-zh/z)**2:.1f} / {100*(1-(1-zh)/(1-z))**2:.1f} %; error {np.sqrt(t2*(1-z)):.2f} -> {np.sqrt(t2*(1-z+ex)):.2f}; average {np.sqrt(t2):.2f}, own {np.sqrt(1000/w):.2f}')
    z1, z2 = w / (w + 4), w / (w + 30); lo, hi = 2 * z1 - 1, 2 * z2
    P(f'    factors at the two ends differ by {z1-z2:.3f}; safe factors from {max(lo,0):.3f} to {min(hi,1):.3f}, that is k_hat from {w/min(hi,1)-w:.2f} to {w/lo-w if lo > 0 else np.inf:.2f}')

P('\nLEVELS THAT MOVE AND THE FACTOR TWO. phi = 0.8, known mean: share lost over the average by k_hat = k/2 is (1 - zhat/(phi z))^2')
for w in (.1, 1.):
    z, zh = w / (w + 1), w / (w + .5); P(f'  w={w} k: {100*(1-zh/(.8*z))**2:.0f} %')

P('\nTABLE 4 FROM THE SOURCE (functions of article10-fitted-k.py, more digits, rounded once)')
M = {'__file__': os.path.join(HERE, 'article10-fitted-k.py'), '__name__': 's220'}
exec(compile(open(M['__file__']).read().rsplit('\nmain()', 1)[0], 'article10-fitted-k.py', 'exec'), M)
for name, (X, W) in M['portfolios']().items():
    q = M['qhat'](X, W, True); z = q * W.sum(1) / (1 + q * W.sum(1)); jk = (M['jack'](X, W, True) / q) ** 2
    P(f'  {name}: units {len(X)}, k_hat {1/q:.6g}, median z {np.median(z):.5f}, jackknife relative variance {jk:.5f}')
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'article10-numbers.out.txt'), 'w').write('\n'.join(out) + '\n')
