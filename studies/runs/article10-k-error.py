"""S221: is the error of a fitted k on public data what normal theory says? EXPLORATION, post hoc: thought of after seeing S220's output (jackknife errors of 1/k_hat far above 2/sum z^2). For article 10.
Portfolios, on-levelling, estimator and jackknife exactly as in S220 (imported). For each portfolio, at its own fitted moments:
  best    2 / sum z_i^2, the smallest relative variance an unbiased estimate of 1/k can have on normal data with known sigma^2 (z_i over the canonical contrasts; Fisher information)
  BS      the relative variance of Buehlmann-Straub's untruncated estimate on normal data (sigma^2 estimated within, included by the delta method)
  jack    the squared jackknife error over q_hat^2 (S220 (e))
  no1     jack again after leaving out the one unit whose removal moves q_hat most (which unit: its share of the volume is printed)
  kurt    excess kurtosis of the standardised unit means (m_j - mu)/sqrt(tau^2 + sigma^2/w_j), 0 for normal data (biased down in small samples)
Nothing is dropped; no other variant was tried.
Run: python3 studies/runs/article10-k-error.py
"""
import importlib.util, os, sys
import numpy as np, scipy.linalg as sl

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'article10-fitted-k.py')).read().rsplit('\nmain()', 1)[0]
S = {'__file__': os.path.join(HERE, 'article10-fitted-k.py'), '__name__': 's220'}
exec(compile(src, 'article10-fitted-k.py', 'exec'), S)


def main():
    out = []
    def P(s):
        out.append(s); print(s)
    P('S221 (exploration, post hoc): relative variance of 1/k_hat, on level')
    P(f"{'':9s}{'units':>6s}{'sum z^2':>9s}{'best':>8s}{'BS':>8s}{'jack':>8s}{'jack/BS':>9s}{'no1':>8s}{'vol. share':>11s}{'kurt':>7s}")
    for name, (X, W) in S['portfolios']().items():
        w, m, ss, df = S['stats'](X, W, True)
        s2, t2 = S['fit'](w, m, ss, df)
        q, J, n = t2 / s2, len(w), df.sum()
        N = sl.null_space(np.ones((1, J)))
        d = sl.eigvalsh(N.T @ np.diag(1 / (q * w)) @ N)   # noise over level, canonical contrasts
        z = 1 / (1 + d)
        # BS: q_hat = (sum eta^2/d / (s2hat) - (J-1)) / sum(1/d) in units of q
        a = (1 + d) / d; A = (1 / d).sum()
        bs = (2 * (a ** 2).sum() + 2 / n * a.sum() ** 2) / A ** 2
        jk = S['jack'](X, W, True) ** 2 / q ** 2
        loo = []
        for i in range(J):
            k = np.arange(J) != i
            s, t = S['fit'](*S['stats'](X[k], W[k], True)); loo.append(t / s)
        i = int(np.argmax(np.abs(np.array(loo) - q))); k = np.arange(J) != i
        q1 = S['qhat'](X[k], W[k], True); j1 = S['jack'](X[k], W[k], True) ** 2 / q1 ** 2
        mu = (z.mean() * 0 + (w * m).sum() / w.sum()); u = (m - mu) / np.sqrt(t2 + s2 / w); u = u - u.mean()
        P(f"{name:9s}{J:6d}{(z**2).sum():9.1f}{2/(z**2).sum():8.3f}{bs:8.3f}{jk:8.3f}{jk/bs:9.1f}{j1:8.3f}{100*w[i]/w.sum():10.1f}%{(u**4).mean()/(u**2).mean()**2-3:7.1f}")
    open(os.path.join(HERE, 'article10-k-error.out.txt'), 'w').write('\n'.join(out) + '\n')


main()
