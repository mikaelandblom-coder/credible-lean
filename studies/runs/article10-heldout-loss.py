"""S223: what does a k that is off by a factor two or four cost on held-out years, against what the formula says? For article 10.

PROTOCOL, written and committed before the first run on real data (2026-12-23). Why: S220's shares of the gain lost are model formulas, not outcomes (objection of both scorers of paper/journal/a10/claims.md).
Dropped design (never run on real data): k fitted on 20 units against k fitted on the rest, realised against predicted. On synthetic data where the model holds it was biased (the rest's k is noisy too, and the
  formula then counts its error on the wrong side), so it could not test anything.
Seen before: S220 and S221 in full, including S220 (g): for each portfolio the held-out errors of the average, own experience and k_hat, and the range of k that beats both. So the ranking of simple rates is known; the
  size of the loss at 2 k_hat, k_hat/2, 4 k_hat, k_hat/4 and any uncertainty for it are not.
Data and fit: S220's (on-level ratios over all units, its estimator, truncated); all units, first h = ceil(T/2) years fit, the rest score; portfolios with h >= 2 (PG15 has h = 1 and is left out). Rule: credibility-weighted average, as S220 (g).
Predicted: the exact mean squared errors for these volumes at the fitted sigma^2, tau^2, average estimated by the rule's own weights. Realised: squared error against the mean of the scored years. Both weighted by scored-year volume.
  Loss(c) = error with c k_hat - error with k_hat, c = 1/4, 1/2, 2, 4. Units: % of the predicted gain of k_hat over the average, and over own experience.
Uncertainty: units drawn with replacement, everything refitted (B = 2000, seed 223), 95 % percentile interval of realised - predicted loss, both in units of the original portfolio's predicted gain. Draws with tau^2-hat <= 0 count as k_hat = infinity:
  their loss is 0, predicted and realised.
PRIMARY. c = 2 and 1/2, gain over the average as unit: does the interval of realised - predicted contain 0? Counts against the formula as a guide: 0 outside in three or more of the 12 (six portfolios, two values).
SECONDARY. c = 4, 1/4. Whether a factor two still beats each simple rate on the held-out years (point values). The realised gain over the predicted gain with interval, for both simple rates: this tests the fitted model, not the formula.
Run: python3 studies/runs/article10-heldout-loss.py   (--synthetic: the code on worlds where the model holds)
"""
import os, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'article10-fitted-k.py')).read().rsplit('\nmain()', 1)[0]
M = {'__file__': os.path.join(HERE, 'article10-fitted-k.py'), '__name__': 's220'}
exec(compile(src, 'article10-fitted-k.py', 'exec'), M)
CS = (.25, .5, 1, 2, 4)


def weights(w1, k):
    J = len(w1)
    if k == 0: return np.eye(J)
    if np.isinf(k): return np.tile(w1 / w1.sum(), (J, 1))
    z = w1 / (w1 + k)
    return np.diag(z) + np.outer(1 - z, z / z.sum())


def one(X, W, h):
    s2, t2 = M['fit'](*M['stats'](X[:, :h], W[:, :h], False))
    w1, w2 = W[:, :h].sum(1), W[:, h:].sum(1)
    m1, y = (W[:, :h] * X[:, :h]).sum(1) / w1, (W[:, h:] * X[:, h:]).sum(1) / np.where(w2 > 0, w2, 1)
    p2 = w2 / w2.sum()
    if t2 <= 0: return None
    k = s2 / t2
    pr, re = {}, {}
    for c in CS + (0, np.inf):
        A = weights(w1, c * k); D = A - np.eye(len(w1))
        pr[c] = (p2 * (t2 * (D ** 2).sum(1) + s2 * (A ** 2 / w1).sum(1))).sum()
        re[c] = (p2 * (A @ m1 - y) ** 2).sum()
    return k, pr, re


def main(ports, B, write=True):
    out = []
    def P(s=''):
        out.append(s); print(s, flush=True)
    rng = np.random.default_rng(223)
    P('S223: loss from c k_hat instead of k_hat on held-out years; % of the predicted gain of k_hat over the average / over own experience')
    outside = 0
    for name, (X, W) in ports.items():
        J, T = X.shape; h = (T + 1) // 2
        if h < 2:
            P(f'\n{name}: not run, {h} fit year'); continue
        Mt = (W * X).sum(0) / W.sum(0); Y = X / np.where(Mt > 0, Mt, 1)
        r0 = one(Y, W, h)
        if r0 is None:
            P(f'\n{name}: k_hat infinite on the fit years, not run'); continue
        k, pr, re = r0
        ga, go = pr[np.inf] - pr[1], pr[0] - pr[1]
        bs, inf = {c: [] for c in CS}, 0; rg = []
        for _ in range(B):
            i = rng.integers(J, size=J)
            Mb = (W[i] * X[i]).sum(0) / W[i].sum(0)
            r = one(X[i] / np.where(Mb > 0, Mb, 1), W[i], h)
            if r is None:
                inf += 1
                for c in CS: bs[c].append(0.0)
                continue
            for c in CS: bs[c].append((r[2][c] - r[2][1]) - (r[1][c] - r[1][1]))
            rg.append((r[2][np.inf] - r[2][1], r[2][0] - r[2][1]))
        rg = np.array(rg)
        q = lambda v, u: '[' + ', '.join(f'{x:.2f}' for x in np.quantile(np.array(v) / u, [.025, .975])) + ']'
        P(f"\n{name}: {J} units, years 1-{h} to {h+1}-{T}, k_hat {k:.4g}; k_hat infinite in {100*inf/B:.1f} % of the bootstrap draws")
        P(f"  gain of k_hat over the average, realised/predicted {(re[np.inf]-re[1])/ga:.2f} {q(rg[:,0], ga)}; over own experience {(re[0]-re[1])/go:.2f} {q(rg[:,1], go)}")
        for c in CS:
            if c == 1: continue
            lp, lr = pr[c] - pr[1], re[c] - re[1]
            lo, hi = np.quantile(bs[c], [.025, .975])
            o = lo > 0 or hi < 0
            if c in (.5, 2): outside += o
            P(f"  c = {c:4}: predicted {100*lp/ga:7.1f} / {100*lp/go:7.1f}   realised {100*lr/ga:7.1f} / {100*lr/go:7.1f}   realised - predicted 95 % [{100*lo/ga:.1f}, {100*hi/ga:.1f}] of the gain over the average{'  OUTSIDE' if o else ''}; "
              f"held out it {'beats' if re[c] < re[np.inf] else 'loses to'} the average and {'beats' if re[c] < re[0] else 'loses to'} own experience")
    P(f'\nPRIMARY: 0 outside the interval in {outside} of the comparisons at c = 1/2, 2')
    if write:
        open(os.path.join(HERE, 'article10-heldout-loss.out.txt'), 'w').write('\n'.join(out) + '\n')


if '--synthetic' in sys.argv:
    r = np.random.default_rng(5); ps = {}
    for a, (J, T, t2) in enumerate(((100, 10, .02), (100, 6, .1), (60, 6, .02), (100, 6, .05), (80, 10, .05), (100, 4, .05))):
        w = 10 ** r.uniform(-1, 1, (J, 1)) * np.ones((1, T))
        ps[f'syn{a}'] = (1 + t2 ** .5 * r.normal(size=(J, 1)) + .3 * r.normal(size=(J, T)) / np.sqrt(w), w)
    main(ps, 300, False)
else:
    main(M['portfolios'](), 2000)
