"""Article 2, checks made in the statement check (paper/journal/a2/statement-check.md). Exact linear algebra
and closed forms, no simulation except part 4.
  1  Theorem 3.4: the determinant identity behind Delta_j < 0, on random volumes.
  2  Common shock, two periods, volume weights, unequal volumes: the cohort's own residuals do not identify
     (C_jj, s_j^2) or Sigma_jj, but contrasts with one other cohort do. At constant volume nothing separates them.
     A parameter combination is estimable by an invariant quadratic form iff it is a linear function of the
     covariances of the contrasts (a row-space test).
  3  The explicit difference used in Section 3.2 of the article.
  4  Section 7: price of the truncated fit against the gain over the portfolio average, separate code.
  5  Proposition 6.13: the classical fit's shortfall tends to 0 with the length of the history.
Run: python3 studies/runs/article2-check.py   (numpy, a few seconds)
"""
import numpy as np

rng = np.random.default_rng(1)

gap = 0.0
for _ in range(2000):
    n = rng.integers(2, 8); w = rng.uniform(.1, 9, n)
    W, Q, R = w.sum(), (w**2).sum(), (1 / w).sum(); a = w / W
    d = 1 - 2*a + (a*a).sum(); h = (1 - 2*a) / w + (a*a / w).sum()
    delta = d.sum() * (w*h).sum() - (w*d).sum() * h.sum()
    twoF = sum((w[s]-w[t])**2 / (w[s]*w[t]) * ((W-w[s]-w[t])**2 + Q - w[s]**2 - w[t]**2) for s in range(n) for t in range(n) if s != t)
    gap = max(gap, abs(2*delta*W*W + twoF) / (1 + abs(twoF)))
print(f"1. Delta_j W^2 = -F on 2000 random volume vectors (2 to 7 periods): largest relative gap {gap:.1e}")

NAMES = ["tau2", "C_jj", "s_j2", "C_ii", "s_i2", "C_ij"]
def tables(wj, wi):
    cells = [("j", t, x) for t, x in enumerate(wj)] + [("i", t, x) for t, x in enumerate(wi)]
    f = [lambda a, b: a[0] == b[0],
         lambda a, b: a[0] == b[0] == "j" and a[1] == b[1],
         lambda a, b: (a == b and a[0] == "j") / a[2],
         lambda a, b: a[0] == b[0] == "i" and a[1] == b[1],
         lambda a, b: (a == b and a[0] == "i") / a[2],
         lambda a, b: a[0] != b[0] and a[1] == b[1]]
    return [np.array([[float(g(a, b)) for b in cells] for a in cells]) for g in f]

def estimable(wj, wi, own):
    V = tables(wj, wi); n, m = len(wj) + len(wi), len(wj)
    P = np.eye(n) - 1 / n
    if own:                                   # only contrasts within cohort j
        P = np.zeros((n, n)); P[:m, :m] = np.eye(m) - 1 / m
    A = np.array([(P @ v @ P).ravel() for v in V]).T
    a = np.array(wj, float) / sum(wj)
    out = []
    for name, t in [("s_j2", [0, 0, 1, 0, 0, 0]), ("C_jj", [0, 1, 0, 0, 0, 0]),
                    ("Sigma_jj", [0, (a*a).sum(), (a*a / np.array(wj)).sum(), 0, 0, 0])]:
        t = np.array(t, float); x = np.linalg.lstsq(A.T, t, rcond=None)[0]
        out.append(f"{name} {'yes' if np.abs(A.T @ x - t).max() < 1e-9 else 'no '}")
    return ", ".join(out)

print("2. Common shock, volume weights: which quantities of cohort j are identified?")
for label, wj, wi in [("volumes (1, 4), other cohort (2, 3)", [1, 4], [2, 3]), ("volumes (2, 2), other cohort (2, 3)", [2, 2], [2, 3])]:
    print(f"   {label}: own residuals: {estimable(wj, wi, True)} | with the other cohort: {estimable(wj, wi, False)}")

worst = 0.0
for _ in range(1000):
    wj, wi = rng.uniform(.2, 5, 2), rng.uniform(.2, 5, 2); ai = wi / wi.sum()
    L = rng.normal(size=(2, 2)); C = L @ L.T; sj, si, tau2 = rng.uniform(.1, 3, 3)
    V = tables(wj, wi); K = sum(p * v for p, v in zip([tau2, C[0, 0], sj, C[1, 1], si, C[0, 1]], V))
    c1, c2 = np.r_[1, 0, -ai], np.r_[0, 1, -ai]
    rhs = sj * (1/wj[0] - 1/wj[1]) - 2 * C[0, 1] * (ai[0] - ai[1])
    worst = max(worst, abs(c1 @ K @ c1 - c2 @ K @ c2 - rhs))
print(f"3. E[(y_j1 - m_i)^2 - (y_j2 - m_i)^2] = s_j^2 (1/w_j1 - 1/w_j2) - 2 C_ij (a_i1 - a_i2): largest gap {worst:.1e}")

print("4. Truncated price against the gain (1 - 1/J) z, units of tau^2, T = 5, 10^6 draws")
for J in (6, 10, 30):
    for z in (.2, .5, .8):
        v = (1 - z) / z; s = 1 + v; n = 1_000_000
        S = s * rng.chisquare(J - 1, n) / (J - 1); V = v * rng.chisquare(J * 4, n) / (J * 4)
        p = (np.maximum(1 - V / S, 0) - z)**2 * S * (J - 1) / J
        print(f"   J={J:2d} z={z}: gain {(1 - 1/J)*z:.3f} | price {p.mean():.3f} +- {2*p.std()/n**.5:.3f}")

print("5. Two cohorts, r = 0.5, tau^2 = 1, sigma^2/w = 4 per period: classical fit at its expected values over the best rule")
print("   " + ", ".join(f"T={T}: {1 + .25*(4/T)/(2 + .75*4/T):.4f}" for T in (2, 5, 20, 200)))
