# Exploration for notes/book-plan.md, section 2 (2026-12-29). Not a study: one design per check, one seed, nothing tuned or dropped.
# (1) Singular K: the price of a simpler rule is Var(P - P*), and prices add along nested classes.
# (2) A fitted rule: MSE = MSE(best) + E(fitted - best)^2 + cross term; the cross term under normal and under skewed (exponential) data.
# The numbers are computed from the true levels, known in a simulation.
import numpy as np
r=np.random.default_rng(2026)
J=4; 
# singular K: cohorts 1,2 identical data
B=np.array([[1,0,0],[1,0,0],[0,1.2,0],[.3,0,1.]]);K=B@B.T;l=K@np.array([.2,.2,.1,.1]);v=2.
def mse(d):return v-2*d@l+d@K@d
N=np.vstack([np.eye(J-1),-np.ones(J-1)]) # contrasts
d0=np.ones(J)/J
def best(d0,A): return d0-A@np.linalg.pinv(A.T@K@A)@(A.T@(K@d0-l))
ds=best(d0,N); A=N[:,:1]; dA=best(d0,A); d=d0+A[:,0]*.7
V=lambda h:h@K@h
print("singular",np.linalg.matrix_rank(K),mse(d)-mse(ds)-V(dA-ds)-V(d-dA))
# fitted: J cohorts, T years, equal volumes, BS with truncation
def run(noise,R=400000,J=5,T=4,tau=.6):
    lev=tau*r.normal(size=(R,J)) if noise=="n" else tau*(r.exponential(size=(R,J))-1)
    e=r.normal(size=(R,J,T)) if noise=="n" else r.exponential(size=(R,J,T))-1
    y=lev[:,:,None]+e; m=y.mean(2); g=m.mean(1,keepdims=True)
    s2=y.var(2,ddof=1).mean(1); t2=np.maximum(m.var(1,ddof=1)-s2/T,0)
    zh=(t2/(t2+s2/T))[:,None]; z=tau**2/(tau**2+1/T)
    Ps=g+z*(m-g); Ph=g+zh*(m-g)
    c=(2*(Ps-lev)*(Ph-Ps)).mean(1); q=((Ph-Ps)**2).mean(1)
    tot=((Ph-lev)**2).mean(1)-((Ps-lev)**2).mean(1)
    print(noise,"square",q.mean().round(5),"cross",c.mean().round(5),"+-",(c.std()/R**.5).round(5),"identity gap",abs(tot-q-c).max())
run("n");run("s")
