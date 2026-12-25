"""Finding 188: the guard that does not know the noise variance, with a share eta of the step (computed; an illustration, not a study).

  python3 -I notes/years_unknown.py      about a minute

One cohort at `m` own standard errors from a given tariff, N independent years with one law on two points (N = 3: also three points), variance of their mean 1. Rule `freeGuard` (Lean): mean of the years less eta times the average step over
the N ways to cut 3*floor(N/3) consecutive years (in a circle) into three blocks. Search over laws (Nelder-Mead, fixed seed), exact expectation by enumeration. Prints, over the grid of m,
the largest price (error minus the best fixed credibility's, m^2/(1 + m^2)) against the proved 1 - eta/3 + eta^2 N/(12 floor(N/3)), the largest error (own experience = 1) against the proved 1 + eta + eta^2 N/(12 floor(N/3)) and the last m at which the rule was never worse than own experience.
"""
import itertools
import numpy as np

rng = np.random.default_rng(188)


def rule(x, eta):
    N = x.shape[1]; n = N // 3; s = 0
    for k in range(N):
        b = np.stack([x[:, [(k + i * n + r) % N for r in range(n)]].mean(1) for i in range(3)], 1); m = b.mean(1); S = b.var(1, ddof=1) / 3
        s = s + np.where(S + m * m > 0, m * S / np.maximum(S + m * m, 1e-300), 0)
    return x.mean(1) - eta * s / N


def error(th, mu, N, K, eta):
    q = np.exp(th[:K] - th[:K].max()); q /= q.sum(); a = th[K:] - (q * th[K:]).sum(); v = (q * a * a).sum()
    if v < 1e-12: return 0
    a = a * np.sqrt(N / v); I = idx[N, K]
    return (q[I].prod(1) * (rule(mu + a[I], eta) - mu) ** 2).sum()


idx = {(N, K): np.array(list(itertools.product(range(K), repeat=N))) for N, K in ((3, 3), (4, 2), (5, 2), (6, 2), (8, 2))}


def worst(mu, N, K, eta, starts=4):
    """Nelder-Mead by hand (numpy only)."""
    best = 0
    for _ in range(starts):
        P = [np.r_[rng.normal(0, 2, K), rng.normal(0, 2, K)]]; P += [P[0] + np.eye(2 * K)[i] for i in range(2 * K)]; F = [error(p, mu, N, K, eta) for p in P]
        for _ in range(140):
            o = np.argsort(F)[::-1]; P = [P[i] for i in o]; F = [F[i] for i in o]; c = np.mean(P[:-1], 0)
            r = c + (c - P[-1]); f = error(r, mu, N, K, eta)
            if f > F[0]:
                e = c + 2 * (c - P[-1]); g = error(e, mu, N, K, eta); P[-1], F[-1] = (e, g) if g > f else (r, f)
            elif f > F[-2]: P[-1], F[-1] = r, f
            else:
                e = c + (P[-1] - c) / 2; g = error(e, mu, N, K, eta)
                if g > F[-1]: P[-1], F[-1] = e, g
                else: P = [P[0]] + [(p + P[0]) / 2 for p in P[1:]]; F = [F[0]] + [error(p, mu, N, K, eta) for p in P[1:]]
        best = max(best, max(F))
    return best


if __name__ == '__main__':
    grid = [0, .1, .2, .35, .5, .7, .9, 1.1, 1.4, 2, 3, 5, 10, 30]
    print('eta    years   largest price (proved)     largest error at m (proved)      not seen worse than own up to m')
    for eta, (N, K) in itertools.product((.5, .25, .125), idx):
        if eta < .5 and N not in (3, 5): continue
        e = [worst(m, N, K, eta) for m in grid]; c = eta * eta * N / (12 * (N // 3)); p = [a - m * m / (1 + m * m) for a, m in zip(e, grid)]; i = int(np.argmax(e))
        safe = next((grid[j - 1] for j in range(len(grid)) if e[j] > 1), None)
        print(f"{eta:<5}{N:5}   {max(p):.3f} at {grid[int(np.argmax(p))]:<4} ({1 - eta/3 + c:.3f})     {e[i]:.3f} at {grid[i]:<5} ({1 + eta + c:.3f})       {safe}", flush=True)
