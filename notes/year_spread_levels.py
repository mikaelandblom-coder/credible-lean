# Finding 55 (D), addition of 2026-12-29: the entity levels are inside the "signal" of the year-aware factor gamma_Q.
# Exact from moments (no simulation), equal volumes, no year shock, Zellner prior in credibility weights, known variances.
# Run: python3 notes/year_spread_levels.py
import numpy as np
rng=np.random.default_rng(1)
for J,k,T,tau2,s2,g in [(30,3,5,1,2,.5),(30,3,5,1,2,0),(60,8,4,.3,2,1.5),(12,4,3,2,1,.2)]:
    X=rng.normal(size=(J,k)); X-=X.mean(0); S=np.linalg.inv(X.T@X); L=S@X.T
    r=s2/T; v=tau2+r; z=tau2/v
    Gam=g*v*S                                   # prior, information in credibility weights 1/(tau2+r)
    B=X.T@X/s2                                  # V_t^{-1}, per-year sampling covariance
    G=X@Gam@X.T+tau2*np.eye(J); W=s2*np.eye(J)
    EQ=(T-1)*np.trace(B@L@W@L.T); Echi=T*np.trace(B@L@G@L.T)+np.trace(B@L@W@L.T)
    gQ=1-EQ/((T-1)*Echi); right=g/(1+g)
    fix=1-(EQ/(T-1)+T*tau2*np.trace(B@L@L.T))/Echi
    # exact total error over entities for tariff factor c then blend z, mean fitted by GLS (equal volumes: plain mean)
    P=np.ones((J,J))/J; H=X@L
    def mse(c):
        A=z*np.eye(J)+(1-z)*(P+c*H)             # predictor A ybar, target theta=X d+U
        Cth=X@Gam@X.T+tau2*np.eye(J); Cy=Cth+r*np.eye(J)
        return np.trace(A@Cy@A.T-2*A@Cth+Cth)
    ex=(mse(gQ)-mse(right)); 
    print(J,k,'gQ %.4f formula %.4f | right %.4f fixed %.4f | extra/(J tau2(1-z)) %.6f formula %.6f'%(gQ,(g+z)/(1+g),right,fix,ex/(J*tau2*(1-z)),z*(1-z)/(1+g)*k/J), 'min?',mse(right)<=min(mse(right+.01),mse(right-.01)))
