"""Finding 16: relative excess of the common shift over the best balanced correction c*.
Model of Finding 16: levels cov tau2*I, noise sigma_j sigma_k R_jk, optimal z, loss weights u.
ev() returns (excess / loss(c*), excess, loss(c*)); excess = sum u (kappa - kappa_bar)^2 / V.
Run: python3 studies/runs/shift-excess.py  (prints the counterexample world and Finding 16's example; rand1() draws random worlds)."""
import numpy as np, sys
rng=np.random.default_rng(1)
def ev(tau2,sig,R,u):
    J=len(u); L=tau2*np.eye(J); S=np.outer(sig,sig)*R; K=L+S
    Ki1=np.linalg.solve(K,np.ones(J)); b=Ki1/Ki1.sum()
    W=[];mse=[]
    for j in range(J):
        e=np.eye(J)[j]; d=e-b; z=d@L@e/(d@K@d); w=b+z*d; W.append(w)
        mse.append(w@K@w-2*w@L@e+L[j,j])
    W=np.array(W); mse=np.array(mse)
    wD=(u[:,None]*(np.eye(J)-W)).sum(0)
    V=wD@K@wD;
    if V<1e-6*(u.sum())**2*np.abs(K).max(): return (-1,0,0)
    kap=W@K@wD-L@wD; U=u.sum()
    kb=(u*kap).sum()/U
    lam=(V+(u*kap).sum())/U; cs=(lam-kap)/V
    Ls=(u*(mse+2*cs*kap+cs**2*V)).sum()
    exc=(u*(kap-kb)**2).sum()/V
    # BLUP balanced loss as reference
    return exc/Ls, exc, Ls
def rand1(J,rmax):
    tau2=10**rng.uniform(-2,1); sig=10**rng.uniform(-1,1,J); rho=rng.uniform(-1/(J-1)+.01,rmax)
    R=np.full((J,J),rho); np.fill_diagonal(R,1); u=10**rng.uniform(-1,1,J)
    return tau2,sig,R,u

if __name__ == "__main__":
    J = 7
    u = np.r_[10., np.full(J - 1, 0.1)]
    R = np.full((J, J), .95); np.fill_diagonal(R, 1)
    print("J=7, u=(10, 0.1 x6), sigma^2=1/u, rho=0.95, tau2=10:", ev(10., 1/np.sqrt(u), R, u))
    R = np.full((3, 3), .5); np.fill_diagonal(R, 1)
    print("Finding 16 example:", ev(1., np.sqrt([.5, 1, 3]), R, np.array([3., 2, 1])))
