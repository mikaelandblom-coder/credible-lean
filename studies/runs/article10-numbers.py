"""S224: every printed number of article 10 that is not in the output of S218 or S220-S223. No simulation: closed forms and quadrature.
Run: python3 studies/runs/article10-numbers.py   (needs numpy, scipy; output article10-numbers.out.txt)
"""
import os
import numpy as np
from scipy import stats, integrate, optimize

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
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'article10-numbers.out.txt'), 'w').write('\n'.join(out) + '\n')
