"""S220: how far off is a fitted k on public data, and what does that cost? For article 10.

PROTOCOL, written and committed before the first run on real data (2026-12-23). The code was tried on synthetic data only (option --synthetic).
Question. A credibility constant k = sigma^2/tau^2 fitted on n units: how far is it from the k of the rest of the same portfolio, and what share of the
  gain of credibility over (i) the average and (ii) own experience would that error cost, by the formula being illustrated?
Theory illustrated (second moments, right noise pattern sigma^2/w, k_hat free of the data priced). With delta = k/k_hat - 1 and z the right factor, the share of the gain lost by using
  k_hat instead of k is ((1-z) delta/(1+z delta))^2 against the average and (z delta/(1+z delta))^2 against own experience; at most (k/k_hat - 1)^2 and (k_hat/k - 1)^2. Safe if 1/2 <= k_hat/k <= 2.
Portfolios (all public sets in studies/data with units x years x volume and at least 60 units; none dropped afterwards):
  WC121     Klugman's workers' compensation, 121 classes x 7 years, loss / payroll, weight payroll
  CASwc, CASca, CASol   Schedule P workers' compensation, commercial auto, other liability; incurred / premium at lag 10, 10 years; companies with premium >= 100 ($000) in every year
  MTPLprov  euMTPL provinces x 3 years, claim count / policy-years ("all" claims)
  PG15      pg15training SubGroup2 x 2 years, claim count / policy-years ("all")
  NFIPcty   Florida flood insurance, 67 counties x 16 years, paid / policy-years
Seen before: all sets have been fitted in full before (S86-S91, S124-S131, S181-S192, S215-S218): I know roughly that WC121 has z spread over [0,1], that the CAS lines have strong company
  differences and a year effect, that NFIP has tau^2-hat near 0 or unstable. No split-sample or jackknife error of k has been computed on any of them.
On-levelling. PRIMARY: each year's ratios are divided by the pooled ratio of that year in the group being fitted. SECONDARY: raw ratios.
Fit. Buehlmann-Straub's unbiased estimators (sigma^2 within, tau^2 from the volume-weighted between sum), tau^2 truncated at 0 (then k_hat = infinity). One estimator, no variants.
PRIMARY. n = 20 units drawn at random without replacement (B = 2000 draws, seed 220), k_S fitted on them, k_C on all other units: share of draws with 1/2 <= k_S/k_C <= 2.
SECONDARY. (a) n = 10, 40. (b) within a factor 1.5. (c) k_S infinite. (d) mean share of the gain lost over the units of S, k_C taken as the right k: ratio of summed losses to summed gains over units and
  draws, against average and own experience; draws with k_C infinite are left out of (d) and (f) and counted in the output. (e) Full portfolio: delete-one jackknife standard error of q = 1/k_hat over q, and a unit bootstrap 95 % interval of k_hat (B = 2000) with its ratio high/low (4 is the
  largest bracket for which one k is safe against both simple rates). (f) Is the jackknife a usable check? For n = 20 and 40: mean over draws of (jackknife SE of q_S)^2 / q_C^2 against the actual mean of (q_S/q_C - 1)^2.
  (g) Held out: means of the first ceil(T/2) years predicted to the remaining years, all units, squared error weighted by held-out volume, k on a grid; the range of k that beats both the average and own
  experience, in units of the full-portfolio k_hat, and the k that minimises the error. (The average is the volume-weighted mean of the fit years; the blend uses the credibility-weighted mean.)
What would count against "a fitted k is usually good enough". In a portfolio: PRIMARY below 50 %, or (d) above 25 % against either simple rate at n = 20; for the check: (f) off by more than a factor two; (g) an
  empty range, or a range that does not contain k_hat.
Caveats known now. k_C has its own error, so the distance overstates that of k_S; the noise pattern is not known to be right (S183-S192: it is not, for company size); draws overlap, so there is no
  standard error from the number of draws: portfolios are the replicates, seven of them, three of one kind.
Run: python3 studies/runs/article10-fitted-k.py  (needs numpy; writes article10-fitted-k.out.txt)
"""
import csv, os, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')


def rows(f):
    with open(os.path.join(DATA, f)) as h:
        return list(csv.DictReader(l for l in h if not l.startswith('#')))


def table(rs, unit, year, loss, vol, ok=None):
    us, ys = sorted({r[unit] for r in rs}), sorted({int(r[year]) for r in rs})
    iu, iy = {u: i for i, u in enumerate(us)}, {y: i for i, y in enumerate(ys)}
    W, S = np.zeros((len(us), len(ys))), np.zeros((len(us), len(ys)))
    for r in rs:
        W[iu[r[unit]], iy[int(r[year])]] += float(r[vol]); S[iu[r[unit]], iy[int(r[year])]] += float(r[loss])
    keep = ok(W) if ok else (W > 0).sum(1) >= 2
    W, S = W[keep], S[keep]
    return np.where(W > 0, S / np.where(W > 0, W, 1), 0.0), W


def portfolios():
    cas = lambda f: table(rows(f), 'GRCODE', 'AY', 'INCUR', 'PREM', lambda W: (W >= 100).all(1))
    return {
        'WC121': table(rows('workerscomp.csv'), 'CL', 'YR', 'LOSS', 'PR'),
        'CASwc': cas('cas-wkcomp.csv'), 'CASca': cas('cas-comauto.csv'), 'CASol': cas('cas-othliab.csv'),
        'MTPLprov': table([r for r in rows('eumtpl-cells.csv') if r['def'] == 'province' and r['type'] == 'all'], 'cohort', 'year', 'N', 'W'),
        'PG15': table([r for r in rows('pg15-cells.csv') if r['type'] == 'all' and r['part'] == 'all'], 'cohort', 'year', 'N', 'W'),
        'NFIPcty': table(rows('nfip/florida-county-year.csv'), 'fips', 'year', 'paid_usd', 'policy_years'),
    }


def stats(X, W, level):
    """Unit sums needed by the fit; X on level within the group if asked."""
    if level:
        M = (W * X).sum(0) / W.sum(0)
        X = X / np.where(M > 0, M, 1)
    w = W.sum(1)
    m = (W * X).sum(1) / w
    return w, m, (W * (X - m[:, None]) ** 2).sum(1), (W > 0).sum(1) - 1


def fit(w, m, ss, df):
    s2 = ss.sum() / df.sum()
    tot = w.sum()
    mu = (w * m).sum() / tot
    t2 = ((w * (m - mu) ** 2).sum() - (len(w) - 1) * s2) / (tot - (w ** 2).sum() / tot)
    return s2, t2


def qhat(X, W, level):
    s2, t2 = fit(*stats(X, W, level))
    return max(t2, 0.0) / s2


def jack(X, W, level):
    n = len(X)
    v = []
    for i in range(n):
        k = np.arange(n) != i
        s2, t2 = fit(*stats(X[k], W[k], level))
        v.append(t2 / s2)
    v = np.array(v)
    return np.sqrt((n - 1) / n * ((v - v.mean()) ** 2).sum())


def lost(w, q, qh):
    """Loss and gains per unit in units of sigma^2 with q = tau^2/sigma^2 right, qh the working one (known mean)."""
    v = 1 / w
    z, zh = q / (q + v), qh / (qh + v)
    g = q + v
    return (zh - z) ** 2 * g, z ** 2 * g, (1 - z) ** 2 * g


def study(name, X, W, level, B, rng, P):
    J, T = X.shape
    q = qhat(X, W, level)
    P(f"\n{name}  units {J}, years {T}, k_hat {1/q if q > 0 else np.inf:.4g} (volume of a median unit {np.median(W.sum(1)):.4g}; z median {np.median(q*W.sum(1)/(1+q*W.sum(1))):.3f}, "
      f"range {np.min(q*W.sum(1)/(1+q*W.sum(1))):.3f}-{np.max(q*W.sum(1)/(1+q*W.sum(1))):.3f})")
    se = jack(X, W, level)
    bs = []
    for _ in range(B):
        i = rng.integers(J, size=J)
        bs.append(qhat(X[i], W[i], level))
    lo, hi = np.quantile(bs, [.025, .975])
    P(f"  (e) jackknife SE(q)/q {se/q if q > 0 else np.inf:.3f}, squared {(se/q)**2 if q > 0 else np.inf:.3f}; bootstrap 95 % for k_hat/k_full [{q/hi if hi > 0 else np.inf:.3f}, {q/lo if lo > 0 else np.inf:.3f}], high/low {hi/lo if lo > 0 else np.inf:.2f}")
    for n in (10, 20, 40):
        if 2 * n > J:
            P(f"  n {n}: not run, needs {2*n} units"); continue
        r, L, js = [], np.zeros(3), []
        for b in range(B):
            p = rng.permutation(J)
            S, C = p[:n], p[n:]
            qs, qc = qhat(X[S], W[S], level), qhat(X[C], W[C], level)
            r.append((qs, qc))
            if qc > 0:
                L += np.array([a.sum() for a in lost(W[S].sum(1), qc, qs)]) / qc
            if n > 10 and b < 400 and qc > 0:
                js.append((jack(X[S], W[S], level) ** 2 / qc ** 2, (qs / qc - 1) ** 2))
        r = np.array(r)
        with np.errstate(divide='ignore', invalid='ignore'):
            ratio = np.where(r[:, 0] > 0, r[:, 1] / r[:, 0], np.inf)   # k_S / k_C
        ok = r[:, 1] > 0
        P(f"  n {n:2d}: k_S/k_C in [1/2,2] {100*np.mean((ratio >= .5) & (ratio <= 2) & ok):5.1f} %, in [2/3,3/2] {100*np.mean((ratio >= 2/3) & (ratio <= 1.5) & ok):5.1f} %, above 2 {100*np.mean((ratio > 2) & ok):5.1f} %, below 1/2 {100*np.mean((ratio < .5) & ok):5.1f} %, "
          f"k_S infinite {100*np.mean(r[:, 0] == 0):4.1f} %, k_C infinite {100*np.mean(~ok):4.1f} %; quartiles {np.quantile(ratio, .25, method='lower'):.2f} {np.quantile(ratio, .5, method='lower'):.2f} {np.quantile(ratio, .75, method='higher'):.2f}")
        P(f"        (d) share of the gain lost: against the average {100*L[0]/L[1]:.1f} %, against own experience {100*L[0]/L[2]:.1f} %; mean (k_C/k_S - 1)^2 {np.mean((r[ok,0]/r[ok,1]-1)**2):.3f}")
        if js:
            js = np.array(js)
            P(f"        (f) jackknife squared {js[:,0].mean():.3f} (median {np.median(js[:,0]):.3f}) against actual {js[:,1].mean():.3f} (median {np.median(js[:,1]):.3f}), {len(js)} draws")
    # (g) held out
    h = (T + 1) // 2
    if level:
        M = (W * X).sum(0) / W.sum(0); Y = X / np.where(M > 0, M, 1)
    else:
        Y = X
    w1, w2 = W[:, :h].sum(1), W[:, h:].sum(1)
    k = (w1 > 0) & (w2 > 0)
    m1 = (W[:, :h] * Y[:, :h]).sum(1)[k] / w1[k]; m2 = (W[:, h:] * Y[:, h:]).sum(1)[k] / w2[k]
    w1, w2 = w1[k], w2[k]
    err = lambda p: (w2 * (p - m2) ** 2).sum() / w2.sum()
    avg, own = err(np.full(len(w1), (w1 * m1).sum() / w1.sum())), err(m1)
    grid = 2.0 ** np.arange(-10, 10.01, .125)
    if q > 0:
        e = []
        for g in grid:
            z = w1 / (w1 + g / q); e.append(err(z * m1 + (1 - z) * (z * m1).sum() / z.sum()))
        e = np.array(e); good = grid[e < min(avg, own)]
        z = w1 / (w1 + 1 / q); e1 = err(z * m1 + (1 - z) * (z * m1).sum() / z.sum())
        P(f"  (g) held out, years 1-{h} to {h+1}-{T}: average {avg:.5g}, own {own:.5g}, k_hat {e1:.5g}, best grid k {e.min():.5g} at {grid[e.argmin()]:.3g} k_hat; beats both for k in " +
          (f"[{good.min():.3g}, {good.max():.3g}] k_hat ({len(good)} of {len(grid)} grid points)" if len(good) else "no grid point"))


def main():
    out = []
    def P(s=''):
        out.append(s); print(s, flush=True)
    rng = np.random.default_rng(220)
    B = 2000
    if '--synthetic' in sys.argv:
        for J, T, t2 in ((120, 7, 1.0), (60, 3, .05)):
            w = 10 ** rng.uniform(-1, 1, (J, 1)) * np.ones((1, T))
            X = 5 + np.sqrt(t2) * rng.normal(size=(J, 1)) + rng.normal(size=(J, T)) / np.sqrt(w)
            study(f'synthetic k={1/t2}', X, w, False, 300, rng, P)
        return
    ports = portfolios()
    for level, t in ((True, 'PRIMARY: each year on level within the group fitted'), (False, 'SECONDARY: raw ratios')):
        P(('' if level else '\n\n') + t)
        for name, (X, W) in ports.items():
            study(name, X, W, level, B, rng, P)
    open(os.path.join(HERE, 'article10-fitted-k.out.txt'), 'w').write('\n'.join(out) + '\n')


main()
