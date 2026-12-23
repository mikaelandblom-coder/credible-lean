"""S226: S223's intervals for realised over predicted gain, with the prediction refitted in every resample. POST HOC correction, script committed before its first run (2026-12-23).

Why. S223 divided the resampled realised gain by the ORIGINAL predicted gain, so the prediction's own error was left out (its loss intervals do refit). A checker's scratch run with refitting gave, for the three gains whose
  S223 interval excludes one: workers' compensation companies, average [-1.27, 0.91]; commercial auto, average [-0.46, 0.98]; provinces, own experience [-3.54, 1.48].
What. S223's data, on-levelling, fit and split. 5000 resamples of units (seed 226). Two scores, both printed for all twelve gains: (a) ratio realised/predicted, both from the resample; (b) realised minus predicted, both from the resample, in
  units of the original predicted gain. Resamples with k_hat infinite: the ratio is undefined and left out (counted), the difference is 0. A gain is said to fall short of the model only if (a) excludes one AND (b) excludes zero.
Run: python3 studies/runs/article10-gain-refit.py
"""
import os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
H = {'__file__': os.path.join(HERE, 'article10-heldout-loss.py'), '__name__': 's223'}
exec(compile(open(H['__file__']).read().split("\nif '--synthetic'")[0], 'article10-heldout-loss.py', 'exec'), H)
rng, B, out = np.random.default_rng(226), 5000, []
def P(s=''):
    out.append(s); print(s, flush=True)


P('S226: gain of k_hat on later years over the predicted gain; 95 % bootstrap intervals with the prediction refitted (5000 resamples)')
for name, (X, W) in H['M']['portfolios']().items():
    J, T = X.shape; h = (T + 1) // 2
    if h < 2: continue
    lev = lambda i: (lambda M: X[i] / np.where(M > 0, M, 1))((W[i] * X[i]).sum(0) / W[i].sum(0))
    k, pr, re = H['one'](lev(np.arange(J)), W, h)
    ref = [(re[a] - re[1], pr[a] - pr[1]) for a in (np.inf, 0)]
    G, inf = [], 0
    for _ in range(B):
        i = rng.integers(J, size=J); r = H['one'](lev(i), W[i], h)
        if r is None: inf += 1; G.append(((0, 0), (0, 0))); continue
        G.append([(r[2][a] - r[2][1], r[1][a] - r[1][1]) for a in (np.inf, 0)])
    G = np.array(G, float)
    P(f'{name}: k_hat infinite in {inf} resamples')
    for j, t in enumerate(('average', 'own experience')):
        ok = G[:, j, 1] > 0
        a = np.quantile(G[ok, j, 0] / G[ok, j, 1], [.025, .975]); b = np.quantile(G[:, j, 0] - G[:, j, 1], [.025, .975]) / ref[j][1]
        P(f'  over {t}: {ref[j][0]/ref[j][1]:.2f}; ratio [{a[0]:.2f}, {a[1]:.2f}]; difference [{b[0]:.2f}, {b[1]:.2f}]{"  SHORT OF THE MODEL" if a[1] < 1 and b[1] < 0 else ""}')
open(os.path.join(HERE, 'article10-gain-refit.out.txt'), 'w').write('\n'.join(out) + '\n')
