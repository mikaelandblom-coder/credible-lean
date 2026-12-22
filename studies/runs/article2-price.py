"""Article 2, Section 6 (S200): every formula and printed number about the price of fitting, recomputed.

Independent of Lean: the general fourth-moment formula is evaluated on the cells, from loadings on
independent sources, and the closed forms of the article are compared with it; exact statements are
also checked by simulation.
  1  Balanced Buhlmann-Straub: first-order estimation term and cross term, closed forms against the
     general formula (kurtosis of levels and noise).
  2  The same fit under normality, exactly: untruncated (closed form, factor (J-1)/(J-3)) and truncated at 0
     (quadrature over the two chi-squares), with a simulation of the truncated fit from raw cells.
  3  Any volumes: closed form of the cross term against the general one; sign of the level part and of the
     noise part; the two-cohort counterexample.
  4  Normal data, best rule on the cohort MEANS, fit from the cells: the cross term is not zero unless the
     rule on the means is the best rule on the cells (first order, and simulated with a repaired fit).
  5  One common shock, constant equal volumes, damped fit: exact zero with normal levels and own noise,
     first-order formula, simulation.
  6  The three-point law: Gaussian moments to order five, and estimating the weights helps.
  7  Fitted Buhlmann-Straub at its expectation on correlated cohorts: two cohorts, and three.
Run: python3 studies/runs/article2-price.py   (needs numpy; about half a minute)
"""
import math
import numpy as np

rng = np.random.default_rng(20261222)


def P(*a): print(*a)


# ------------------------------------------------------------------ the general formula
def cross(Ls, var, k4, a, terms):
    """2E[AB], A = a'y, B = sum (y'Qy - E) g'y; y = Ls @ sources (independent, var, fourth cumulants k4)."""
    C = Ls * var @ Ls.T
    gauss = kurt = 0.0
    for Q, g in terms:
        gauss += 4 * (C @ a) @ Q @ (C @ g)
        kurt += 2 * np.sum(k4 * np.einsum('ps,pq,qs->s', Ls, Q, Ls) * (a @ Ls) * (g @ Ls))
    return gauss, kurt


def cov_quad(Ls, var, k4, Q, R):
    C = Ls * var @ Ls.T
    return 2 * np.trace(Q @ C @ R @ C) + np.sum(k4 * np.einsum('ps,pq,qs->s', Ls, Q, Ls) * np.einsum('ps,pq,qs->s', Ls, R, Ls))


def bs_setup(w, tau2, sig2, gL, gN, j):
    """Joint vector: J*T cells, then the target's level. Sources: J levels, J*T noises."""
    J, T = w.shape; n = J * T
    Ls = np.zeros((n + 1, J + n)); var = np.zeros(J + n); k4 = np.zeros(J + n)
    var[:J] = tau2; k4[:J] = gL * tau2**2
    for i in range(J):
        for t in range(T):
            p = i * T + t; Ls[p, i] = 1; Ls[p, J + p] = 1
            var[J + p] = sig2 / w[i, t]; k4[J + p] = gN * sig2**2 / w[i, t]**2
    Ls[n, j] = 1
    W = w.sum(1); M = np.zeros((J, n + 1))
    for i in range(J): M[i, i * T:(i + 1) * T] = w[i] / W[i]
    Rm = np.zeros((n, n + 1))
    for i in range(J):
        for t in range(T): Rm[i * T + t, i * T + t] = 1; Rm[i * T + t] -= M[i]
    Qs = (Rm.T * w.ravel()) @ Rm / (J * (T - 1))
    x = W / W.sum(); D = M - x @ M
    Qb = (D.T * W) @ D
    c = W.sum() - (W**2).sum() / W.sum()
    Qt = (Qb - (J - 1) * Qs) / c
    z = W / (W + sig2 / tau2); Z = z.sum(); b = z / Z
    al = (1 - z[j]) * b; al[j] += z[j]
    e = np.zeros(J); e[j] = 1
    lam = -(z[j] * (1 - z[j]) * (e - b) + (1 - z[j]) * (z * (1 - z) - (z * (1 - z)).sum() * b) / Z)
    a = al @ M; a[n] -= 1
    g = lam @ M
    terms = [(Qs / sig2 - Qt / tau2, g)]        # B = (s2hat/s2 - t2hat/t2) lambda'm
    return Ls, var, k4, a, terms, dict(W=W, z=z, al=al, lam=lam, c=c, M=M, Qs=Qs, Qt=Qt)


def bs_closed(w, tau2, sig2, gL, gN, j, s):
    J, T = w.shape; W, al, lam, c = s['W'], s['al'], s['lam'], s['c']
    h = ((w / W[:, None])**2).sum(1); e = np.zeros(J); e[j] = 1
    kL, kN = gL * tau2**2, gN * sig2**2
    TP = kN / (J * (T - 1)) * np.sum(al * lam * (1 - h) / W)
    TB = np.sum(lam * (1 - W / W.sum()) * (kL * W * (al - e) + kN * h * al / W))
    return 2 * ((1 / sig2 + (J - 1) / (c * tau2)) * TP - TB / (c * tau2))


P('1. Balanced Buhlmann-Straub: closed forms against the general formula, in % of (1 - z) tau^2')
for J, T, z, gL, gN in [(6, 5, .5, 0, 0), (8, 5, .7, 3, 0), (8, 5, .7, 0, 3), (10, 4, .3, 6, 3), (3, 2, .8, 1, 6)]:
    v = (1 - z) / z; w = np.ones((J, T)); s2 = v * T
    Ls, var, k4, a, terms, s = bs_setup(w, 1., s2, gL, gN, 0)
    ga, ku = cross(Ls, var, k4, a, terms)
    Q, g = terms[0]; K = (1 + v)
    g3 = cov_quad(Ls, var, k4, Q, Q) * K * (s['lam']**2).sum()
    f3 = (1 - 1 / J) * (1 - z) / z * (2 / (J * (T - 1)) + 2 / (J - 1) + z * z * (gL + gN / T) / J)
    fc = -2 * (1 - 1 / J) * z * (1 - z) * (gL + gN / T) / J
    P(f'   J={J} T={T} z={z} gL={gL} gN={gN}: estimation term {100*g3/(1-z):8.3f} closed {100*f3:8.3f} | cross term {100*(ga+ku)/(1-z):8.3f} closed {100*fc:8.3f} (Gaussian part {ga:.1e})')

# ------------------------------------------------------------------ 2
P('\n2. Balanced Buhlmann-Straub, normal data: the price of fitting in % of (1 - z) tau^2')
P('   first order | exact, tau2hat not truncated ((J-1)/(J-3) times it) | exact, truncated at 0 (quadrature) | simulated from raw cells, truncated (+- 2 SE)')


def chi_nodes(k, m=4000):
    sd = math.sqrt(2 * k); hi = k + 14 * sd + 40
    u = (np.arange(m) + .5) / m; x = hi * u**2; dx = 2 * hi * u / m
    lp = (k / 2 - 1) * np.log(x) - x / 2 - (k / 2) * math.log(2) - math.lgamma(k / 2)
    p = np.exp(lp) * dx
    return x, p


def exact_trunc(J, T, z):
    v = (1 - z) / z; s = 1 + v
    x, p = chi_nodes(J - 1); y, q = chi_nodes(J * (T - 1))
    S2 = s * x / (J - 1); vh = v * y / (J * (T - 1))
    assert abs(p.sum() - 1) < 1e-5 and abs(q.sum() - 1) < 1e-5
    tot = 0.
    for S, pp in zip(S2, p):
        zh = np.maximum(0, 1 - vh / S); tot += pp * S * np.sum(q * (zh - z)**2)
    return (1 - 1 / J) * tot / (1 - z)


def sim_bs(J, T, z, N=200000):
    v = (1 - z) / z; L = rng.normal(size=(N, J)); x = L[:, :, None] + rng.normal(size=(N, J, T)) * math.sqrt(v * T)
    m = x.mean(2); mb = m.mean(1, keepdims=True); S = ((m - mb)**2).sum(1) / (J - 1)
    vh = ((x - m[:, :, None])**2).sum((1, 2)) / (J * (T - 1)) / T
    zh = np.maximum(0, 1 - vh / S)[:, None]
    d = ((mb + zh * (m - mb) - L)**2 - (mb + z * (m - mb) - L)**2).mean(1) / (1 - z)
    return d.mean(), 2 * d.std() / math.sqrt(N)


for J in (6, 10, 30):
    for z in (.2, .5, .8):
        T = 5; f1 = 2 / J * (1 + (J - 1) / (J * (T - 1))) * (1 - z) / z
        si, se = sim_bs(J, T, z)
        P(f'   J={J:2d} T={T} z={z}: {100*f1:7.1f} | {100*f1*(J-1)/(J-3):7.1f} | {100*exact_trunc(J,T,z):6.1f} | {100*si:6.1f} +- {100*se:.1f}')
P('   (true-parameter MSE is (1 - z) tau^2 (1 + (1 - z)/(J z)), because the mean is estimated)')

# ------------------------------------------------------------------ 3
P('\n3. Buhlmann-Straub, any volumes')
gap = 0; lev = -1e9; npos = 0; N3 = 4000
for _ in range(N3):
    J, T = rng.integers(2, 9), rng.integers(2, 7)
    w = np.exp(rng.normal(0, rng.uniform(0, 2), (J, T)) + rng.normal(0, 1.5, (J, 1))); s2 = math.exp(rng.normal(1, 2)); j = rng.integers(J)
    r = []
    for gL, gN in ((1, 0), (0, 1)):
        Ls, var, k4, a, terms, s = bs_setup(w, 1., s2, gL, gN, j)
        ga, ku = cross(Ls, var, k4, a, terms); cl = bs_closed(w, 1., s2, gL, gN, j, s)
        scale = 1 - s['z'][j]
        gap = max(gap, abs(ga + ku - cl) / scale); r.append(cl / scale)
    lev = max(lev, r[0]); npos += r[1] > 1e-9
P(f'   {N3} random worlds (J 2-8, T 2-6): max |general - closed| / ((1 - z) tau^2) {gap:.1e}; largest level part {lev:.1e} (<= 0: proved); noise part positive in {npos}')
w = np.array([[1., 8], [10, 10]]); Ls, var, k4, a, terms, s = bs_setup(w, 1., 20., 0, 1, 0)
P(f'   volumes (1, 8), (10, 10), tau^2 = 1, sigma^2 = 20: z = {s["z"].round(3)}, noise part, cohort 1: {bs_closed(w,1.,20.,0,1,0,s)/(1-s["z"][0]):+.3f} (1 - z) tau^2 per unit of excess kurtosis')


def level_identity():
    """sum lam m (al - e_j) = (1-z_j)^2/Z^3 [ ... ] >= 0, the identity behind the sign of the level part."""
    g = 0
    for _ in range(5000):
        J = rng.integers(2, 9); W = np.exp(rng.normal(0, 2, J)); k = math.exp(rng.normal(0, 2)); z = W / (W + k); Z = z.sum(); j = 0; b = z / Z; e = np.eye(J)[0]
        al = (1 - z[j]) * b + z[j] * e; lam = -(z[j] * (1 - z[j]) * (e - b) + (1 - z[j]) * (z * (1 - z) - (z * (1 - z)).sum() * b) / Z)
        m = W * (1 - W / W.sum()); o = np.arange(J) != j; R = z[o].sum(); s2 = (z[o]**2).sum(); mo, zo = m[o], z[o]
        rhs = (1 - z[j])**2 / Z**3 * (m[j] * z[j] * R * (R * R + s2) + z[j] * (mo * zo**2 * (R + zo)).sum() + R * (mo * zo**3).sum() - s2 * (mo * zo**2).sum())
        lhs = (lam * m * (al - e)).sum(); g = max(g, abs(lhs - rhs) / (np.abs(lam * m * (al - e)).sum()))
    return g


P(f'   identity for the level part, 5000 random worlds: largest relative gap {level_identity():.1e}')
J, T = 8, 5; W = 4 ** (np.arange(J) / (J - 1)); sh = np.full((J, T), 1 / T); sh[0] = [.9, .025, .025, .025, .025]; w = W[:, None] * sh
for nm, ww in (('90 % of cohort 1 in one period', w), ('even periods', W[:, None] * np.full((J, T), 1 / T))):
    *_, s = bs_setup(ww, 1., 1., 0, 3, 0); f = bs_closed(ww, 1., 1., 0, 3, 0, s) / (1 - s['z'][0]); al = s['al']; tot = []
    for _ in range(8):
        n = 50000; L = rng.normal(size=(n, J)); x = L[:, :, None] + rng.laplace(size=(n, J, T)) / math.sqrt(2) / np.sqrt(ww); m = (x * ww).sum(2) / W
        s2 = (ww * (x - m[:, :, None])**2).sum((1, 2)) / (J * (T - 1)); mb = (m @ W) / W.sum(); t2 = np.maximum(((W * (m - mb[:, None])**2).sum(1) - (J - 1) * s2) / s['c'], 1e-9)
        z = W / (W + (s2 / t2)[:, None]); b = z / z.sum(1, keepdims=True); pr = z[:, 0] * m[:, 0] + (1 - z[:, 0]) * (b * m).sum(1); kn = m @ al
        tot.append(200 * (kn - L[:, 0]) * (pr - kn) / (1 - s['z'][0]))
    tot = np.concatenate(tot); P(f'   J=8 T=5, volumes 1 to 4, sigma^2 = tau^2 (z from 0.5 to 0.8), Laplace noise, normal levels, {nm}: cohort 1 first order {100*f:+.1f} %, simulated {tot.mean():+.1f} +- {2*tot.std()/math.sqrt(len(tot)):.1f} %')


# ------------------------------------------------------------------ 4
def m2_world(w, c, tau2):
    J, T = w.shape; n = J * T; C = np.zeros((n, n))
    for i in range(J):
        for k in range(J):
            for t in range(T):
                C[i * T + t, k * T + t] += c[i, k] / math.sqrt(w[i, t] * w[k, t])
                if i == k: C[i * T + t, i * T:(i + 1) * T] += tau2
    return C


def m2_forms(w):
    J, T = w.shape; n = J * T; W = w.sum(1); M = np.zeros((J, n))
    for i in range(J): M[i, i * T:(i + 1) * T] = w[i] / W[i]
    R = np.eye(n)
    for i in range(J): R[i * T:(i + 1) * T] -= M[i]
    S = {}
    for i in range(J):
        for k in range(J):
            sq = np.sqrt(w[i] * w[k]); s = sq.sum(); F = (R[i * T:(i + 1) * T].T * sq) @ R[k * T:(k + 1) * T]
            S[i, k] = (F + F.T) / 2 * s / (W[i] * W[k]) / (T - 2 + s * s / (W[i] * W[k]))
    x = W / W.sum(); D = M - x @ M
    tau = ((D.T * x) @ D - sum(x[i] * S[i, i] for i in range(J)) + sum(x[i] * x[k] * S[i, k] for i in range(J) for k in range(J))) / (1 - (x**2).sum())
    return M, S, tau


def blup(K, l):
    Ki = np.linalg.inv(K); o = np.ones(len(K)); b = Ki @ o / (o @ Ki @ o); return Ki @ l + (1 - o @ Ki @ l) * b


def normal_cross(w, c, tau2, j):
    J, T = w.shape; C = m2_world(w, c, tau2); M, S, tau = m2_forms(w); K = M @ C @ M.T
    e = np.zeros(J); e[j] = tau2; d = blup(K, e); lj = np.zeros(J * T); lj[j * T:(j + 1) * T] = tau2
    bias = max(abs((S[i, k] * C).sum() - (K[i, k] - tau2 * (i == k))) for i in range(J) for k in range(J)); assert bias < 1e-9 and abs((tau * C).sum() - tau2) < 1e-9
    Ki = np.linalg.inv(K); o = np.ones(J); b = Ki @ o / (o @ Ki @ o); Q0 = Ki - np.outer(b, o @ Ki)
    Ca = C @ (M.T @ d) - lj; tot = 4 * Ca @ tau @ (C @ (M.T @ Q0[:, j]))
    for i in range(J):
        for k in range(J): tot += 4 * Ca @ (S[i, k] + (tau if i == k else 0)) @ (C @ (M.T @ (-Q0[:, i] * d[k])))
    mse = d @ K @ d - 2 * d @ e + tau2; dc = blup(C, lj); mc = dc @ C @ dc - 2 * dc @ lj + tau2
    return 100 * tot / mse, 100 * (mse / mc - 1), d, mse


def sim_normal(w, c, tau2, j, N=400000):
    """Two cohorts, normal data; fit: own variances, own correlation clipped to [-0.95, 0.95], tau2hat truncated at 0."""
    J, T = w.shape; _, _, d, mse = normal_cross(w, c, tau2, j); W = w.sum(1); a = w / W[:, None]
    L = rng.normal(size=(N, J)) * math.sqrt(tau2); ch = np.linalg.cholesky(c)
    x = L[:, :, None] + np.einsum('ik,nkt->nit', ch, rng.normal(size=(N, J, T))) / np.sqrt(w)
    m = (x * a).sum(2); r = x - m[:, :, None]
    s11, s22 = [(w[i] * r[:, i]**2).sum(1) / (T - 1) for i in (0, 1)]
    sq = np.sqrt(w[0] * w[1]); g = sq.sum() / (W[0] * W[1]); c12 = (sq * r[:, 0] * r[:, 1]).sum(1) / (T - 2 + sq.sum()**2 / (W[0] * W[1]))
    c12 = np.clip(c12 / np.sqrt(s11 * s22), -.95, .95) * np.sqrt(s11 * s22)
    S11, S22, S12 = s11 / W[0], s22 / W[1], g * c12; t2 = np.maximum(0, (m[:, 0] - m[:, 1])**2 / 2 - (S11 + S22) / 2 + S12)
    V = S11 + S22 - 2 * S12 + 2 * t2; d1 = (S22 - S12 + 2 * t2) / V if j == 0 else (S22 - S12) / V   # own weight of cohort 1 (two cohorts)
    A = m @ d - L[:, j]; B = (d1 - d[0]) * (m[:, 0] - m[:, 1]); u = 200 * A * B / mse; b2 = 100 * B * B / mse
    return u.mean(), 2 * u.std() / math.sqrt(N), b2.mean()


P('\n4. Normal data, (M2), best rule on the cohort means with the unbiased fit of the article: cross term, first order (undamped fit)')
P('   and simulated (repaired fit), in % of the known-parameter MSE of the rule on the means; last column: how much that MSE is above the best rule on the cells')
for nm, w in (('crossing volumes (1,4,1,4), (4,1,4,1)', np.array([[1., 4, 1, 4], [4, 1, 4, 1]])), ('proportional volumes (1,4,1,4), (2,8,2,8)', np.array([[1., 4, 1, 4], [2, 8, 2, 8]]))):
    for rho in (.3, .6, .9):
        c = 4 * np.array([[1, rho], [rho, 1]]); f, ex, _, _ = normal_cross(w, c, 1., 0); si, se, b2 = sim_normal(w, c, 1., 0)
        P(f'   {nm}, sigma^2 = 4, rho = {rho}: first order {f:+6.2f} | simulated {si:+6.2f} +- {se:.2f} (E B^2 {b2:.1f}) | {ex:6.1f}')
lo, hi, n4 = 0, 0, 3000; ab = []
for _ in range(n4):
    J, T = rng.integers(2, 5), rng.integers(3, 7); w = np.exp(rng.normal(0, 1, (J, T))); X = rng.normal(size=(J, 2)); R = X @ X.T + np.diag(rng.exponential(.5, J)); D = 1 / np.sqrt(np.diag(R))
    ab.append(normal_cross(w, R * np.outer(D, D) * math.exp(rng.normal(0, 1)), 1., 0)[0])
ab = np.array(ab)
P(f'   {n4} random worlds (J 2-4, T 3-6, uneven volumes, random correlations): first-order cross term from {ab.min():.1f} to {ab.max():.1f} %, median {np.median(ab):.2f} %, below -0.01 % in {(ab<-.01).sum()} worlds, above 0.01 % in {(ab>.01).sum()}')

# ------------------------------------------------------------------ 5
P('\n5. One common shock, constant equal volumes, damped pooled fit zhat = t2/(t2 + v + (1 - theta) c): 2E[AB] averaged over cohorts, in % of (1 - z) tau^2')


def draw(law, size):
    if law == 'normal': return rng.normal(size=size)
    if law == 'laplace': return rng.laplace(size=size) / math.sqrt(2)
    return rng.exponential(size=size) - 1


def sim_shock(J, T, tau2, v, c, th, lawL, lawS, lawE, N=400000, B=8):
    z = tau2 / (tau2 + v); out = []
    for _ in range(B):
        n = N // B; L = draw(lawL, (n, J)) * math.sqrt(tau2); eta = draw(lawS, (n, 1, T)) * math.sqrt(c * T); x = L[:, :, None] + eta + draw(lawE, (n, J, T)) * math.sqrt(v * T)
        m = x.mean(2); mb = m.mean(1, keepdims=True); r = x - m[:, :, None]; S = ((m - mb)**2).sum(1) / (J - 1)
        tot = (r**2).sum((1, 2)) / (J * (T - 1)) / T; pair = ((r.sum(1)**2).sum(1) - (r**2).sum((1, 2))) / (J * (J - 1) * (T - 1)) / T
        vh = tot - pair; ch = np.maximum(pair, 0); t2 = np.maximum(S - vh, 0); zh = t2 / (t2 + vh + (1 - th) * ch)
        A = mb + z * (m - mb) - L; Bb = (zh - z)[:, None] * (m - mb); out.append(200 * (A * Bb).mean(1) / ((1 - z) * tau2))
    o = np.concatenate(out); return o.mean(), 2 * o.std() / math.sqrt(len(o))


def shock_formula(J, T, tau2, v, c, th, gL, gN):
    s = tau2 + v; h = (1 - th) * c
    return -200 * (J - 1) * tau2**2 * v * (gN / T * v + gL * (v + h)) / (J**2 * s * (s + h)**2) / (v * tau2 / s)


for J in (10, 40):
    for th in (0., .5, 1.):
        r1 = sim_shock(J, 5, 1., .5, 1., th, 'normal', 'exp', 'normal'); r2 = sim_shock(J, 5, 1., .5, 1., th, 'laplace', 'exp', 'laplace'); f = shock_formula(J, 5, 1., .5, 1., th, 3, 3)
        P(f'   J={J} theta={th}: exponential shock, normal rest {r1[0]:+.2f} +- {r1[1]:.2f} (exact: 0) | Laplace levels and noise {r2[0]:+.2f} +- {r2[1]:.2f}, first order {f:+.2f}')

# ------------------------------------------------------------------ 6
P('\n6. y1 = beta + U1, y2 = beta + U2, U1 in {0, +-sqrt 3} (2/3, 1/6, 1/6), U2 normal; weights 1/2 +- c g, g = 1{|y1 - y2| > 1}')
phi = lambda x: math.exp(-x * x / 2) / math.sqrt(2 * math.pi); Phi = lambda x: .5 * math.erfc(-x / math.sqrt(2))


def tail_moments(u):
    """E over U2 of 1{|u - U2| > 1} (1, U2, U2^2)."""
    lo_, hi_ = u - 1, u + 1; m0 = Phi(hi_) - Phi(lo_); m1 = phi(lo_) - phi(hi_); m2 = m0 + lo_ * phi(lo_) - hi_ * phi(hi_)
    return 1 - m0, -m1, 1 - m2


D = G = 0
for u, p in ((0., 2 / 3), (math.sqrt(3), 1 / 6), (-math.sqrt(3), 1 / 6)):
    t0, t1, t2_ = tail_moments(u); D += p * (u * u * t0 - t2_); G += p * (u * u * t0 - 2 * u * t1 + t2_)
c0 = -D / (2 * G)
P(f'   E[(U1^2 - U2^2) g] = {D:.4f}, E[g (y1 - y2)^2] = {G:.4f}; excess c^2 {G:.4f} + c {D:.4f}, smallest at c = {c0:.4f}: {c0*c0*G + c0*D:.2e} (known-parameter MSE 1/2)')

# ------------------------------------------------------------------ 7
P('\n7. Buhlmann-Straub with sigma^2hat, tau^2hat at their expectations (tau^2 - cbar), on correlated cohorts: MSE over the best')


def ratio(v, r, tau2, j=0):
    v = np.asarray(v, float); J = len(v); N = r * np.sqrt(np.outer(v, v)); np.fill_diagonal(N, v); K = N + tau2 * np.eye(J); wt = 1 / v
    o = np.outer(wt, wt); np.fill_diagonal(o, 0); cb = (o * N).sum() / o.sum(); t = max(tau2 - cb, 1e-12); e = np.zeros(J); e[j] = 1
    m = lambda d: d @ K @ d - 2 * tau2 * d[j] + tau2
    return m(blup(np.diag(t + v), t * e)) / m(blup(K, tau2 * e)), tau2 - cb


mx = 0
for _ in range(20000):
    v = np.exp(rng.normal(0, 2, 2)); r = rng.uniform(-.95, .95); t = math.exp(rng.normal(0, 2)); q, tt = ratio(v, r, t)
    if tt > 1e-9: mx = max(mx, abs(q - (1 + r * r * v[1] / (2 * t + (1 - r * r) * v[1])))); assert q <= 1 / (1 - r * r) + 1e-9
P(f'   two cohorts, 20000 worlds with tau^2 > cbar: ratio = 1 + rho^2 v2 / (2 tau^2 + (1 - rho^2) v2) to {mx:.1e}, never above 1/(1 - rho^2)')
best = (0,)
r = .5
for lv2 in np.linspace(-3, 3, 61):
    for lv3 in np.linspace(0, 10, 51):
        v = np.array([1, math.exp(lv2), math.exp(lv3)]); wt = 1 / v; o = np.outer(wt, wt); np.fill_diagonal(o, 0); cb = (o * r * np.sqrt(np.outer(v, v))).sum() / o.sum()
        for j in range(3):
            q = ratio(v, r, cb * (1 + 1e-6), j)[0]
            if q > best[0]: best = (q, v, cb, j)
P(f'   three cohorts, all correlations 0.5: up to {best[0]:.4f} on a grid (noise variances {np.round(best[1],3)}, tau^2 = {best[2]:.4f}, cohort {best[3]+1}); bound for ignoring the correlation with true tau^2: {(2+.5)**2/(4*.5*2):.4f}')
