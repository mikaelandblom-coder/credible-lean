"""Finding 187: credibility judged against next year's level (computed; an illustration, not a study).

  python3 -I notes/next_level.py      seconds

J cohorts, five years, volumes log-uniform 1 to 5, steady; claims counts, 20 expected a year on average; levels gamma with sd 22 % (credibility about one half to three quarters). Rule: one k by the score with
separate-year noise numbers (three blocks of years, 184 without its index), total kept. Error = volume-weighted, against the level of year six, 600 portfolios; own experience on the same portfolio = 100.
Drifts: `none`; `free`: a jump of 10 % after the last year, independent of everything; `away x` / `towards x`: every cohort's distance to the average grows / shrinks by the share x after the last year;
`walk x`: every level takes a random step with sd x every year, also within the five years; `return`: levels wander around a fixed level (yearly memory 0.5, sd 15 %).
`cap` is lambda(4R + 2 sqrt(2R)), R = 5, in own experience's noise, the bound of the theorem for the extra error; `extra` what it was.
"""
import numpy as np
rng = np.random.default_rng(187); T = 5; R = 600; u = np.array([[1, 0, -1], [0, 1, -1]])

def run(J, drift, x=0.):
    out = np.zeros((R, 4))
    for i in range(R):
        w = np.exp(rng.uniform(0, np.log(5), J)); w *= 20/w.mean(); m = rng.gamma(1/.05, .05, J); L = np.repeat(m[:, None], T+1, 1)
        if drift == 'walk': L = np.maximum(m[:, None] + np.cumsum(x*rng.standard_normal((J, T+1)), 1), .05)
        if drift == 'return':
            d = np.zeros((J, T+1)); d[:, 0] = .15*rng.standard_normal(J)
            for t in range(1, T+1): d[:, t] = .5*d[:, t-1] + .15*np.sqrt(.75)*rng.standard_normal(J)
            L = np.maximum(m[:, None] + d, .05)
        if drift == 'free': L[:, T] = L[:, T-1] + .1*rng.standard_normal(J)
        mb = (w*m).sum()/w.sum()
        if drift in ('away', 'towards'): L[:, T] = m + (x if drift == 'away' else -x)*(m - mb)
        X = rng.poisson(w[:, None]*L[:, :T])/w[:, None]; y = X.mean(1); W = T*w; a = (W*y).sum()/W.sum()
        b = np.stack([X[:, :2].mean(1), X[:, 2:4].mean(1), X[:, 4]], 1); A, B, C = .4, .4, .2; d1, d2 = b[:, 0]-b[:, 2], b[:, 1]-b[:, 2]
        s = W*(A*A*d1*d1 + B*B*d2*d2 + (C*C-A*A-B*B)*d1*d2); h = W/W.sum(); best, r = 0., y
        for q in np.linspace(0, .995, 200):
            p = q/(q + (1-q)*W.mean()); c = (1-p)/(1-p+p*W); sc = (c*c*W*(y-a)**2).sum() - 2*(c*s*(1-h)).sum()
            if sc < best: best, r = sc, y - c*(y-a)
        r = r + (W*(y-r)).sum()/W.sum(); b6 = L[:, T]; past = L[:, :T].mean(1); e = lambda v, t: (W*(v-t)**2).sum()
        out[i] = e(y, b6), e(r, b6), e(y, past), e(r, past)
    o = out.mean(0); V = 5*T*0 + J*1.  # own noise: one unit per cohort (Poisson, mean level 1)
    return 100*o[1]/o[0], 100*o[3]/o[2], ((o[1]-o[0]) - (o[3]-o[2]))/V, o[0]/V

print('cohorts  drift           rule, own = 100: next year   level of the five years   extra, cohorts\' noise per cohort   own error   cap')
for J in (50, 500):
    for d, x in (('none', 0), ('free', 0), ('away', .1), ('away', .3), ('towards', .1), ('towards', .3), ('walk', .03), ('walk', .08), ('return', 0)):
        a, b, c, v = run(J, d, x); cap = f"{x*(20+2*np.sqrt(10)):.2f}" if d in ('away', 'towards') else '-'
        print(f"{J:7}  {d+(' '+str(x) if x else ''):15}{a:18.0f}{b:28.0f}{c:30.2f}{v:26.2f}{cap:>9}")
