"""S212: is a rate whose credibility factor is fitted on the same portfolio, without the cohort itself, safe? (notes/goal-safety.md, S3)
Checks the formulas of Finding 135 against simulated portfolios. J cohorts, volumes over a factor 7, tau2_hat = truncated moment estimate
from the other cohorts, z_j = tau2_hat/(tau2_hat + v_j), v_j known. 'excess' = MSE(rule) - MSE(benchmark), relative to tau2.
Run: python3 studies/runs/safe-fitted.py > studies/runs/safe-fitted.out.txt   (about 30 seconds)"""
import numpy as np
rng = np.random.default_rng(212)
R, J = 200000, 20
v = np.geomspace(.38, 2.66, J)
def draw(kind, shape):
    if kind == "normal": return rng.normal(size=shape)
    s = 1.5; m = np.exp(s * s / 2); return (np.exp(s * rng.normal(size=shape)) - m) / (m * np.sqrt(np.exp(s * s) - 1))   # skewed, mean 0, var 1

def zhat(y, j, contrasts=False):
    """factor of cohort j from the others: squares about the tariff 0, or only differences between the others"""
    k = np.arange(J) != j; w = 1 / v[k] / (1 / v[k]).sum(); m = y[:, k] @ w
    if contrasts:
        t = (((y[:, k] - m[:, None]) ** 2) @ w - (w * v[k]).sum() + (w * w * v[k]).sum()) / (1 - (w * w).sum())
    else: t = (y[:, k] ** 2) @ w - (w * v[k]).sum()
    t = np.maximum(t, 0); return t / (t + v[j]), m
def row(name, sim, form, se): print(f"  {name:66s} simulated {sim: .4f} (se {se:.4f})  formula {form: .4f}")
def ex(a, b): d = a ** 2 - b ** 2; return d.mean(), d.std() / np.sqrt(len(d))

for kind in ("normal", "skewed"):
    for t2 in (.05, .3):
        print(f"{kind} claims, tau2 = {t2}, J = {J}: cohorts losing to the benchmark (excess formula), and the smallest, the largest cohort")
        th = np.sqrt(t2) * draw(kind, (R, J)); y = th + np.sqrt(v) * draw(kind, (R, J)); lose = [0, 0]
        for j in range(J):
            z, m = zhat(y, j); a = t2 + v[j]; zs = t2 / a; rms = np.sqrt(((z - zs) ** 2).mean()); lose[0] += rms > zs; lose[1] += rms > 1 - zs
            if j in (0, J - 1):
                f = a * (z ** 2).mean() - 2 * t2 * z.mean()
                e = ex(z * y[:, j] - th[:, j], th[:, j]); row(f"cohort {j}: right z {zs:.2f}, mean z {z.mean():.2f}, sd {z.std():.2f} | tariff", e[0] / t2, f / t2, e[1] / t2)
                e = ex(z * y[:, j] + (1 - z) * m - th[:, j], m - th[:, j]); row(f"cohort {j} | average of the others (formula: upper bound)", e[0] / t2, f / t2, e[1] / t2)
        print(f"  cohorts losing: to the tariff {lose[0]}, to own experience {lose[1]}")
print("common shock C of variance .5 on every cohort, normal, tau2 = .3; cohort 0, tariff; v includes the shock")
t2 = .3; c2 = .5; th = np.sqrt(t2) * rng.normal(size=(R, J)); C = np.sqrt(c2) * rng.normal(size=(R, 1)); y = th + C + np.sqrt(v) * rng.normal(size=(R, J))
for con in (False, True):
    z = zhat(y, 0, con)[0]; f = (t2 + v[0] + c2) * (z ** 2).mean() - 2 * t2 * z.mean(); e = ex(z * y[:, 0] - th[:, 0], th[:, 0])
    row("factor from " + ("differences between the others" if con else "squares about the tariff"), e[0] / t2, f / t2, e[1] / t2)
print("two cohorts, tau2 = 1, shock 0 or +-3 with P(shock) = 1/9 (variance 1), right z = 1/2; z_1 = 1/2 if |y_2| > 1, else 0 (exact enumeration)")
for flip in (0, 1):
    s = f = 0
    for a in (-1, 1):
        for b in (-1, 1):
            for c, p in ((0, 8 / 9), (3, 1 / 18), (-3, 1 / 18)):
                M = 1.5 if flip else .5; z = M * ((abs(b + c) > 1) != bool(flip)); q = p / 4
                s += q * ((z * (a + c) - a) ** 2 - a * a); f += q * (2 * z * z - 2 * z)
    print(f"  {'z_1 = 3/2 if |y_2| <= 1, else 0' if flip else 'z_1 = 1/2 if |y_2| > 1, else 0':34s} true excess {s: .4f}  formula {f: .4f}")
