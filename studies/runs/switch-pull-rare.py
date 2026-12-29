"""EXPLORATION after the review of S267 (2026-12-29), post hoc: the reviewer found laws with beta/alpha >= 2; computed again here from scratch, exactly.
Many cohorts, equal volumes, T years, each year a loss with chance p (else none), its size fixed within the cohort; own noise variance pulled to the pool with the
package's weight Z (limit formula for equal volumes), tau^2 by eq. (39), total kept. beta/alpha sets the border in h = tau^2/s: 0.84 at 1, none from 2.
Sizes: (size, share of the cohorts). Levels are added to the losses, as in the model. Exact sums over the number of loss years.
"""
from math import comb, sqrt, erf, exp, pi
def border(R):
    if R >= 2: return "none"
    lo, hi = 0., 400.
    for _ in range(80):
        h = (lo+hi)/2; P = .5*(1+erf(h/sqrt(2))); p = exp(-h*h/2)/sqrt(2*pi)
        if R*((1+h*h)*P+h*p) > 2*h*(h*P+p): lo = h
        else: hi = h
    return f"{hi:.2f}"
def law(T, p, sizes):
    st = [(comb(T, n)*p**n*(1-p)**(T-n)*q, sqrt(T)*z*(n/T-p), z*z*n*(T-n)/T/(T-1)) for z, q in sizes for n in range(T+1)]   # weight, sqrt(T)*mean error, own variance
    E = lambda f: sum(w*f(e, o) for w, e, o in st)
    c = E(lambda e, o: o); A = 2/(T-1); b = max(0, (E(lambda e, o: (o-c)**2)-A*c*c)/(1+A)); Z = b/(b+A*(c*c+b))
    f = lambda o: c/(Z*o+(1-Z)*c); a = E(lambda e, o: f(o)); m = E(lambda e, o: e*f(o))/a; B = E(lambda e, o: f(o)**2*(e-m)**2)/c
    return Z, m/sqrt(c), B/a
for T in (3, 5, 10, 20):
    for p in (.02, .05, .1, .2, .3):
        out = []
        for name, s in (("one size", [(1, 1)]), ("size 1 or 3, half each", [(1, .5), (3, .5)]), ("size 1, or 5 in 10 %", [(1, .9), (5, .1)])):
            Z, m, r = law(T, p, s); out.append(f"{name}: Z {Z:.2f} b {m:+.2f} beta/alpha {r:.2f} border {border(r)}")
        print(f"T={T:2d} chance {p:.2f} | " + " | ".join(out))
