"""Finding 184: the rule for a realistic portfolio, how large its bound is and what the rule does (computed; an illustration, not evidence).

  python3 -I notes/robust_table.py [draws per portfolio=60] [portfolios=20]     about a minute, seed 184

World: claims counts (Poisson), or rare large claims (1 % of the claims cost 100 times the rest, Poisson many), levels gamma with CV 0.3 around 1, five years, cohort sizes log-uniform 1 to 5 times 20
expected claims a year, every cohort's volume multiplied by its own log-normal factor (sd 0.3) each year, year factors log-normal (sd 0.15). Rule: weights q = the smallest year volume, floor at 1/1.5
of the smallest year factor, vectors of length one by three blocks of years, k on a grid of 200 credibilities, one constant for the total. Index `all`: every cohort in the basket; `others`: the
basket without the cohort itself.
`errors`: Sum w(rate - level)^2 after scaling every table to the true total, own experience with known year factors = 100, mean over the portfolios. `worse`: share of portfolios where the rule's mean
error is above raw own experience's (own means, no index). `need`: the bound's price against own experience on the table is below that experience's own noise V (median of 5 portfolios); world's V, vm,
Q and the floor taken from the true world, rho the exact fourth moment.
"""
import sys, math
import numpy as np
arg = [int(a) for a in sys.argv[1:]]; DR = arg[0] if arg else 60; NP = arg[1] if len(arg) > 1 else 20
T = 5

def triangle(pi):
    order = np.argsort(-pi); S = np.zeros(3); g = np.zeros(T, int)
    for t in order: k = int(np.argmin(S)); g[t] = k; S[k] += pi[t]
    A, B, C = S
    if max(S) > .5: return np.zeros((T, 2))
    r = (C*C - A*A - B*B) / (2*A*B); s = math.sqrt(max(0, 1 - r*r))
    return np.array([[1, 0], [r, s], [-(A + B*r)/C, -B*s/C]])[g]

def portfolio(J, seed, base=20):
    rng = np.random.default_rng([184, J, seed]); size = base*np.exp(rng.uniform(0, math.log(5), J)); mu = rng.gamma(1/.09, .09, J)
    return mu, size[:, None]*np.exp(rng.normal(0, .3, (J, T))), np.exp(rng.normal(0, .15, T))

def bound(mu, w, f, rare, kind):
    """price of index_price_le over V; c2, c3, c4 = moments of one claim of mean one, claims compound Poisson"""
    c2, c3, c4 = ((.99 + .01*100**k)/1.99**k if rare else 1. for k in (2, 3, 4))
    W = w.sum(1); pi = w/W[:, None]; q = w.min(1); Q = (q*mu).sum(); B = 1 - q*mu/Q if kind == 'others' else np.ones(len(mu))
    G = 1.5/f.min(); r = B[:, None]*f[None, :]; assert r.min() >= 1/G
    s2 = c2*mu[:, None]*f[None, :]/w; tau = s2/r**2; v = W*(pi**2*tau).sum(1); V = v.sum(); vm = v.max(); share = (q[:, None]/Q)**2*s2
    d = G**2*(share.sum(0)[None, :] - share)*((mu/B)[:, None]**2 + tau)
    if kind == 'all':
        x = mu[:, None]*f[None, :]; rho = (q[:, None]/Q)**2*(x**2*s2 + 2*x*c3*x/w**2 + c4*x/w**3 + 3*s2**2); d = 2*(d + G**2*rho/r**2)
    E = (W[:, None]*pi*d).sum(); g = mu/B - mu; gap = (W*(g - (W*g).sum()/W.sum())**2).sum()
    dl = 1 - W.min()/W.max(); sc = (1+dl)*math.log((3+dl)/(1-dl)); h = 1 + 2**.5
    return ((2*h*sc**.5 + 8)*math.sqrt(vm*V) + 7*vm + 2*h*math.sqrt(vm*sc*E) + 6*math.sqrt(V*E) + 2*E + 2*2**.5*(V**.5+E**.5)*(E**.5+gap**.5))/V, E/vm

def run(mu, w, f, rare, rng):
    J = len(mu); W = w.sum(1); pi = w/W[:, None]; q = w.min(1); Q = (q*mu).sum(); U = np.array([triangle(p) for p in pi])
    ps = np.linspace(0, 1, 201)[:, None]; P = ps/(ps + (1-ps)*W.mean()); sh = (1-P)/(1-P+P*W[None, :]); h = W/W.sum(); lam = w*mu[:, None]*f[None, :]; tot = (W*mu).sum()
    err = lambda g: (W*(g*tot/(W*g).sum() - mu)**2).sum(); out = np.zeros((DR, 6))
    for i in range(DR):
        n = rng.poisson(lam); x = (n + 99*rng.binomial(n, .01))/1.99/w if rare else n/w
        res = [err((pi*x/f[None, :]).sum(1)), err((pi*x).sum(1))]
        for kind in ('all', 'others'):
            S = (q[:, None]*x).sum(0)[None, :] - (q[:, None]*x if kind == 'others' else 0)
            z = x/np.maximum(S/Q, f.min()/1.5); y = (pi*z).sum(1); s = W*(np.einsum('jt,jtl->jl', pi*z, U)**2).sum(1); a = y - (W*y).sum()/W.sum()
            c = sh[np.argmin((sh**2*(W*a*a)).sum(1) - 2*(sh*(s*(1-h))).sum(1))]; rt = y - c*a; res += [err(y), err(rt + (W*(y-rt)).sum()/W.sum())]
        out[i] = res
    return out.mean(0)

if __name__ == '__main__':
    print('claims  cohorts   errors: raw own   own/all   rule/all   own/others   rule/others     worse than raw own: rule/all %   rule/others %')
    for rare in (0, 1):
        for J in (20, 30, 50, 100, 300, 1000):
            n = NP if J < 1000 else max(3, NP//3); m = np.array([run(*portfolio(J, s), rare, np.random.default_rng([1, J, s, rare])) for s in range(n)]); e = 100*(m/m[:, :1]).mean(0)
            print(f"{'rare' if rare else 'counts':8}{J:7}{e[1]:18.0f}{e[2]:10.0f}{e[3]:11.0f}{e[4]:13.0f}{e[5]:14.0f}{100*(m[:, 3] > m[:, 1]).mean():34.0f}{100*(m[:, 5] > m[:, 1]).mean():16.0f}", flush=True)
        for kind in ('all', 'others'):
            print(f"  bound over V, {kind}: " + ', '.join(f"{J}: {np.median([bound(*portfolio(J, s), rare, kind)[0] for s in range(5)]):.2f}" for J in (100, 1000, 3000, 5000, 7000, 10000, 20000)), flush=True)
