"""Check of Finding 130 (Credibility/Core/OwnWeight.lean): when the own-data weight leaves [0, 1], any number of cohorts.

K = tau2 I + V, any weights b with sum one and b_j != 1, R = sum_{i != j} b_i m_i / (1 - b_j), c the best weight
on m_j against R. Claim: 1 - c = (V_jj - cov(e_j, R)) / Var(m_j - R), so c > 1 iff cov(e_j, R) > V_jj, and
c < 0 iff cov(e_j, R) > E(R - mu_j)^2. For the GLS b, c = b_j + z_j (1 - b_j) with z_j of eq. (26).
"""
import numpy as np
rng = np.random.default_rng(1)
n = over = zover = under = zunder = 0
worst = 0.0
for _ in range(60000):
    J = int(rng.integers(2, 8))
    A = rng.normal(size=(J, int(rng.integers(1, J + 2)))) * np.exp(1.2 * rng.normal(size=(J, 1)))
    A = np.abs(A) if rng.random() < .5 else A
    V = A @ A.T
    t = np.exp(2 * rng.normal() - 1)
    K = V + t * np.eye(J)
    gls = np.linalg.solve(K, np.ones(J)); gls /= gls.sum()
    any_b = rng.dirichlet(np.ones(J))
    for b, is_gls in ((gls, True), (any_b, False)):
        for j in range(J):
            if abs(1 - b[j]) < 1e-4:
                continue
            e = np.eye(J)[j]
            gap = (e - b) @ K @ (e - b)
            # best z against m = b.m, computed from the six moments, not from the claim
            varA, varB, cov = V[j, j], b @ K @ b - 2 * t * b[j] + t, V[j] @ b
            z = (varB - cov) / gap
            c = b[j] + z * (1 - b[j])
            R = b.copy(); R[j] = 0; R /= 1 - b[j]
            shared, D = V[j] @ R, (e - R) @ K @ (e - R)
            mseR = t + R @ K @ R
            worst = max(worst, abs((1 - c) - (V[j, j] - shared) / D) / (1 + abs(c)),
                        abs(c - (mseR - shared) / D) / (1 + abs(c)))
            if is_gls:
                n += 1; over += c > 1; zover += z > 1; under += c < 0; zunder += z < 0
print(f"worst relative gap {worst:.1e}")
print(f"GLS weights, {n} cohorts: c > 1 {over}, z > 1 {zover}, c < 0 {under}, z < 0 {zunder}")
