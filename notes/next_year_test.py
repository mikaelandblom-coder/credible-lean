"""Finding 185: how often the next-year limit shows a gain (computed; an illustration, not a study).

  python3 -I notes/next_year_test.py [portfolios=400] [seed=185]     under a minute

World: J cohorts, five years, volumes log-uniform 1 to 5 times a base (mean 20 expected claims a year) moving by +-20 % a year, levels gamma with the spread that makes credibility after four years one
half on average, every year's claims times a factor (sd 0 or 15 %), claims Poisson, size 1 (`count`) or log-normal with CV 3 capped at 50 times the mean (`capped`). Tables: own experience and
Buhlmann-Straub (moment estimates), both from the years before, no index; one constant added to the new table so that it asks for own experience's total at the new year's volumes. One factor per single claim:
right for claims that are compound Poisson given the year. eta = 1/(4q), q = sum of squared claims over volume in the years before, lowered where the cap asks for it.
Yes = evidence of 20 or more. `last`: year five alone. `row`: years three to five (a table needs two years before it), products of the yearly evidence. `one`: that eta. `mix`: average of the evidence over
eta, eta/2, ... eta/16, taken after multiplying the years (thought of after the first run). `normal`: a one-sided 5 % normal test on year five's claims, for comparison; it has no guarantee.
`false`: the new table moved along the same direction until its true gain is zero in every year (largest share of the four tests of the evidence, and the normal test).
Last block: false yes at a true gain of zero when every cohort-year's claims also share a random factor of their own (variance over mean of a count 2, 3, 4): the units are then not independent.
"""
import sys, math
import numpy as np
arg = [int(a) for a in sys.argv[1:]]; R = arg[0] if arg else 400; rng = np.random.default_rng(arg[1] if len(arg) > 1 else 185); T = 5; L20 = math.log(20)
u = np.exp(math.sqrt(math.log(10))*rng.standard_normal(400000) - math.log(10)/2); u = np.minimum(u, 50); SIZES = u/u.mean(); CAP = 50/u.mean()

def bs(S, W):
    n = S.shape[1]; w = W.sum(1); y = S.sum(1)/w; J = len(w); Wt = w.sum(); yb = S.sum()/Wt
    s2 = (W*(S/W - y[:, None])**2).sum()/(J*(n-1)); t2 = ((w*(y-yb)**2).sum() - (J-1)*s2)/(Wt - (w*w).sum()/Wt)
    if t2 <= 0: return y, np.full(J, yb)
    z = w/(w + s2/t2); mu = (z*y).sum()/z.sum(); return y, y - (1-z)*(y-mu)

mix = lambda v: v.max() + math.log(np.exp(v - v.max()).mean())

def portfolio(J, law, sd, extra=0.):
    base = np.exp(rng.uniform(0, math.log(5), J)); base *= 20/base.mean(); W = base[:, None]*rng.uniform(.8, 1.2, (J, T))
    phi = 1. if law == 'count' else (SIZES**2).mean(); cap = 1. if law == 'count' else CAP
    tau2 = phi/80; mu = rng.gamma(1/tau2, tau2, J); s = math.log(1 + sd*sd); f = np.exp(rng.normal(-s/2, s**.5, T)); lam = W*mu[:, None]*f
    N = rng.poisson(lam*rng.gamma(lam/extra, extra/lam) if extra else lam); ids = [np.repeat(np.arange(J), N[:, t]) for t in range(T)]
    X = [np.ones(len(i)) if law == 'count' else SIZES[rng.integers(0, len(SIZES), len(i))] for i in ids]
    S = np.stack([np.bincount(ids[t], X[t], J) for t in range(T)], 1); Q = [float((x*x).sum()) for x in X]
    row = {0: np.zeros(5), 1: np.zeros(5)}; out = {}
    for t in range(2, T):
        y, r = bs(S[:, :t], W[:, :t]); w, m = W[:, t], mu*f[t]; r = r + (w*(y - r)).sum()/w.sum(); d = y - r
        if abs(d).max() < 1e-12: continue
        q = sum(Q[:t])/W[:, :t].sum(); s0 = 2*(w*d*(y-m)).sum()/(w*d*d).sum()
        for null, rr in ((0, r), (1, y - s0*d)):
            dd = y - rr; eta = min(1/(4*q), .9/(2*cap*max(dd.max(), 1e-12))); a = (w*(y*y - rr*rr)).sum(); z = dd[ids[t]]*X[t]
            v = np.array([e*a + np.log1p(-2*e*z).sum() for e in eta*2.**-np.arange(5)]); row[null] = row[null] + v
            if t == T-1:
                out[null, 'last one'] = v[0] > L20; out[null, 'last mix'] = mix(v) > L20
                seen = w*(y*y - rr*rr) - 2*dd*S[:, t]; out[null, 'normal'] = seen.sum() > 1.645*2*math.sqrt((z*z).sum())
        if t == T-1: out['gain'] = 100*(w*((y-m)**2 - (r-m)**2)).sum()/(w*(y-m)**2).sum()
    for null in (0, 1): out[null, 'row one'] = row[null][0] > L20; out[null, 'row mix'] = mix(row[null]) > L20
    return out

KEYS = ('last one', 'last mix', 'row one', 'row mix', 'normal')
print('claims  shock %  cohorts   gain, % of own error   yes: last one   last mix   row one   row mix   normal   false: evidence   normal')
for law in ('count', 'capped'):
    for sd in (0, .15):
        for J in (50, 100, 200, 300, 500, 1000, 2000):
            n = max(100, min(R, 100000//J)); o = [portfolio(J, law, sd) for _ in range(n)]; m = lambda k: 100*np.mean([float(x.get(k, 0)) for x in o])
            print(f"{law:7}{100*sd:8.0f}{J:9}{m('gain')/100:18.0f}{m((0, 'last one')):19.0f}{m((0, 'last mix')):11.0f}{m((0, 'row one')):10.0f}{m((0, 'row mix')):10.0f}{m((0, 'normal')):9.0f}{max(m((1, k)) for k in KEYS[:4]):14.1f}{m((1, 'normal')):14.1f}   ({n})", flush=True)
print('counts, 200 cohorts, false yes % (last one, normal) with a cohort-year factor; variance over mean at the average cell: ' + ', '.join(f"{1+e}: {100*np.mean([x.get((1, 'last one'), 0) for x in o]):.1f}, {100*np.mean([x.get((1, 'normal'), 0) for x in o]):.1f}" for e in (1, 2, 3) for o in [[portfolio(200, 'count', 0, e) for _ in range(5*R//2)]]))
