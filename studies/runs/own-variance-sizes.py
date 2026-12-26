"""S244. Counterexample to a wider reading of Finding 198: claim sizes that move with the level.
A cohort is, with probability 1/2 each, 'many small' (Poisson 20 claims a year of size 1) or 'few large' (Poisson 1 claim of size 10); 3 years of equal
volume, own noise variances, tau2 = 25 known and right. Average rate against the expected claims 15, in %; +- is 2 SE. Exploration, found by review.
Run: python3 studies/runs/own-variance-sizes.py   (a few seconds)"""
import numpy as np
r = np.random.default_rng(244)
def run(n, J, many, few):   # (claims a year, size) of the two kinds
    c = r.random((n, J)) < .5
    X = np.where(c[..., None], many[1] * r.poisson(many[0], (n, J, 3)), few[1] * r.poisson(few[0], (n, J, 3))).astype(float)
    mu, t2 = (many[0] * many[1] + few[0] * few[1]) / 2, ((many[0] * many[1] - few[0] * few[1]) / 2) ** 2
    m, s = X.mean(-1), X.var(-1, ddof=1); z = t2 / (t2 + s / 3); M = (z * m).sum(1) / z.sum(1)
    a = (z * m + (1 - z) * M[:, None]).mean(1) / mu - 1
    return f"{100 * a.mean():+.2f} +- {200 * a.std() / n ** .5:.2f} %"
for J, n in ((2, 1000000), (20, 200000)):
    print(f"{J} cohorts: sizes move against the level {run(n, J, (20, 1), (1, 10))}; one size, the level moves the number only {run(n, J, (20, 1), (10, 1))}")
