"""S225: can the advice of article 10 be followed? How often a bootstrap range for k contains k, how far k differs between random halves, and how the average share lost in S220 is spread over draws.

PROTOCOL, written and committed before the first run (2026-12-23). Seen before: a checker of the draft (round 3) ran scratch code with other draws and reported (A) coverage 89 % (20 cohorts, normal levels) and 77 %
  (exponential levels), misses with k below the range, harmonic mean above 2k in 11 and 22 %; (B) random halves of the seven portfolios more than a factor two apart in 88, 62, 28, 38, 51, 4, 68 %; (C) more than 25 % lost in
  20, 11, 16, 36 % of draws (classes, auto, liability, provinces); (D) the volume-weighted sum loses less than on normal data in all 27 skewed designs. This run repeats them with our own code and seed. The advice in the
  article is changed whatever comes out only as far as these numbers support it.
A. Synthetic. J = 10, 20, 40, 80 independent cohorts, T = 5 periods, volumes over a factor 30 on a log scale, k = median total volume (median z = 1/2), sigma^2 = k, tau^2 = 1. Levels normal or exponential (centred), noise normal.
   Classical estimator, tau^2 truncated at 0 (k_hat infinite). Range: 2.5 and 97.5 % points of k_hat over 400 resamples of cohorts. 1000 replications. PRIMARY: share of replications whose range contains k (nominal 95 %).
   Also: k below or above the range; harmonic mean of the ends above 2k; arithmetic mean below k/2; upper end infinite.
B. The seven portfolios of S220, on level within each half: 2000 random splits into halves, share with k more than a factor two apart (one infinite counts as apart, both infinite as not).
C. S220's draws of 20 units (own seed, 2000 draws): share of draws in which more than 25 %, and more than 100 %, of the gain over the average or over own experience, summed over the 20 units, is lost; the rest's k taken as right.
D. S222's designs again with a volume-weighted sum over the cohorts (promised in S222's protocol, not reported there): 100 000 draws, other seed; number of the 27 skewed designs where the share lost is above that of normal data, and largest ratio.
Counts against the advice "get a range by resampling the units": coverage below 85 % with 20 cohorts and normal levels.
Run: python3 studies/runs/article10-range.py   (output article10-range.out.txt)
"""
import os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def load(f, name, cut='\nmain()'):
    m = {'__file__': os.path.join(HERE, f), '__name__': name}
    exec(compile(open(m['__file__']).read().rsplit(cut, 1)[0], f, 'exec'), m)
    return m


S = load('article10-fitted-k.py', 's220')
Q = load('article10-same-data.py', 's222')
rng = np.random.default_rng(225)
out = []
def P(s=''):
    out.append(s); print(s, flush=True)


def khat(w, m, ss, df):
    """Classical estimator, vectorised over the last axis; infinite when tau^2 <= 0."""
    s2 = ss.sum(-1) / df.sum(-1); tot = w.sum(-1)
    mu = (w * m).sum(-1) / tot
    t2 = ((w * (m - mu[..., None]) ** 2).sum(-1) - (w.shape[-1] - 1) * s2) / (tot - (w ** 2).sum(-1) / tot)
    with np.errstate(divide='ignore', invalid='ignore'):
        return np.where(t2 > 0, s2 / np.where(t2 > 0, t2, 1), np.inf)


P('A. Bootstrap range for k, synthetic; % of 1000 replications')
P('  J  levels      contains k   k below   k above   upper end infinite   harmonic mean > 2k   arithmetic mean < k/2')
T = 5
for J in (10, 20, 40, 80):
    w = 30 ** (np.arange(J) / (J - 1)); k = np.median(w); df = np.full(J, T - 1)
    for law in ('normal', 'exponential'):
        c = np.zeros(6)
        for _ in range(1000):
            u = rng.normal(size=J) if law == 'normal' else rng.exponential(size=J) - 1
            m = u + rng.normal(size=J) * np.sqrt(k / w); ss = k * rng.chisquare(T - 1, J)
            i = rng.integers(J, size=(400, J))
            b = khat(w[i], m[i], ss[i], df[i])
            lo, hi = np.quantile(b, .025, method='lower'), np.quantile(b, .975, method='higher')
            har = 2 / (1 / lo + (0 if np.isinf(hi) else 1 / hi)) if np.isfinite(lo) else np.inf
            c += [lo <= k <= hi, k < lo, k > hi, np.isinf(hi), har > 2 * k, (lo + hi) / 2 < k / 2]
        P(f'{J:4d}  {law:12s}{c[0]/10:9.1f}{c[1]/10:10.1f}{c[2]/10:10.1f}{c[3]/10:15.1f}{c[4]/10:22.1f}{c[5]/10:22.1f}')

ports = S['portfolios']()
P('\nB. Random halves, % of 2000 splits with k more than a factor two apart')
for name, (X, W) in ports.items():
    n = len(X); a = 0
    for _ in range(2000):
        p = rng.permutation(n); q = [S['qhat'](X[i], W[i], True) for i in (p[:n // 2], p[n // 2:])]
        a += (max(q) > 2 * min(q)) if max(q) > 0 else 0
    P(f'  {name}: {a/20:.1f}')

P('\nC. Draws of 20 units, % of 2000 draws that lose more than 25 % / 100 % of the gain')
for name, (X, W) in ports.items():
    sh = []
    for _ in range(2000):
        p = rng.permutation(len(X)); qs, qc = S['qhat'](X[p[:20]], W[p[:20]], True), S['qhat'](X[p[20:]], W[p[20:]], True)
        if qc > 0:
            L = [a.sum() for a in S['lost'](W[p[:20]].sum(1), qc, qs)]; sh.append((L[0] / L[1], L[0] / L[2]))
    sh = np.array(sh)
    P(f'  {name}: over the average {100*np.mean(sh[:,0]>.25):.1f} / {100*np.mean(sh[:,0]>1):.1f}; over own experience {100*np.mean(sh[:,1]>.25):.1f} / {100*np.mean(sh[:,1]>1):.1f}; over either {100*np.mean(sh.max(1)>.25):.1f} / {100*np.mean(sh.max(1)>1):.1f}  ({len(sh)} draws)')

P('\nD. Volume-weighted sum over the cohorts, share lost (%) against the average / own experience: laws NN, NG, GN, GG (levels, noise)')
Q['rng'] = np.random.default_rng(2252)
above, worst = 0, 0.
for J in (10, 20, 40):
    for zm in (.2, .5, .8):
        res = {}
        for law in ('NN', 'NG', 'GN', 'GG'):
            w = 30 ** (np.arange(J) / (J - 1)); Wt = T * w; s2 = np.median(Wt) * (1 - zm) / zm; E = 0
            for _ in range(50):
                u, x = Q['draw'](J, w, s2, law, 2000); m = x.mean(2)
                ss = (w[None, :, None] * (x - m[:, :, None]) ** 2).sum(2)
                kh = khat(np.broadcast_to(Wt, m.shape), m, ss, np.full(m.shape, T - 1))
                f, avg = Q['rule'](m, Wt, kh); b, _ = Q['rule'](m, Wt, np.full(len(m), s2))
                E = E + np.array([(((p - u) ** 2).mean(0) * w).sum() for p in (f, b, avg, m)])
            res[law] = ((E[0] - E[1]) / (E[2] - E[1]), (E[0] - E[1]) / (E[3] - E[1]))
        for law in ('NG', 'GN', 'GG'):
            r = max(res[law][i] / res['NN'][i] for i in (0, 1)); above += r > 1; worst = max(worst, r)
        P(f'  J={J} z={zm}: ' + '; '.join(f'{l} {100*v[0]:.1f}/{100*v[1]:.1f}' for l, v in res.items()))
P(f'  skewed designs above normal data: {above} of 27; largest ratio {worst:.2f}')
open(os.path.join(HERE, 'article10-range.out.txt'), 'w').write('\n'.join(out) + '\n')
