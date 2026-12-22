# S202 (exploration, conjecture). Is there one threshold for "is the fitted factor worth it?" in every portfolio?
# Near tau2 = 0 the predictor is linear in tau2, so price/gain of the fit truncated at 0 should tend to
# R(h) = E(max(h+Z,0)-h)^2 / h^2, h = tau2 / sd(tau2^), Z normal: free of volumes, correlation and claims law.
# R(h) = 1 at h = 0.840; untruncated, 1/h^2, so h = 1. Noise covariance known here; one covariance matrix per row.
# Run: python3 studies/runs/worth-any-k.py normal ; python3 studies/runs/worth-any-k.py skewed   (about a minute each)
import os; os.environ["OPENBLAS_NUM_THREADS"]="4"
import numpy as np, math
rng=np.random.default_rng(3)
Phi=lambda x:.5*(1+math.erf(x/2**.5)); phi=lambda x:math.exp(-x*x/2)/(2*math.pi)**.5
R=lambda h:(h*h*Phi(-h)+Phi(h)-h*phi(h))/h/h
lo,hi=.5,1.
for _ in range(50):
    m=(lo+hi)/2; lo,hi=(m,hi) if R(m)>1 else (lo,m)
print("h* =",round(lo,4),"limit R(.5),R(.84),R(1.5) =",[round(R(h),2) for h in(.5,.84,1.5)])
def world(J,kind):
    w=np.exp(rng.uniform(0,math.log(30),J)); w/=w.mean()
    D=np.diag(1/w)
    if kind=="indep": return D
    if kind=="equal volumes": return np.eye(J)
    if kind=="regional+common":            # common shock with unequal loadings, 5 regional shocks, own noise
        l=rng.uniform(.3,1,J); r=rng.integers(0,5,J); G=np.eye(5)[r]
        return D+.3*np.outer(l,l)+.3*G@G.T
def run(J,kind,h,N,law,infl=1.):
    S=world(J,kind); one=np.ones(J); Si=np.linalg.inv(S)
    P=Si-np.outer(Si@one,Si@one)/(one@Si@one)       # locally best invariant quadratic for tau2 at tau2=0, Sigma known
    PP=P@P; c=np.trace(PP); 
    sd0=math.sqrt(2/c)
    t=h*sd0*infl
    # recompute sd at the true tau2
    for _ in range(30):
        K=S+t*np.eye(J); A=PP/c; sd=math.sqrt(2*np.trace(A@K@A@K)); t=h*sd*infl
    lam,U=np.linalg.eigh(S); L=np.linalg.cholesky(S)
    def z(n):
        if law=="normal": return rng.standard_normal((n,J))
        return rng.gamma(.5,1,(n,J))*2**.5-.5*2**.5 # skew 2.8, exc kurt 12
    W=np.array_split(np.arange(N),max(1,N*J//4000000))
    def pred(y,t):  # BLUP of all levels with tau2=t (vector)
        yt=y@U; o=one@U; d=1/(lam[None]+t[:,None]); mu=(yt*o*d).sum(1)/(o*o*d).sum(1)
        return mu[:,None]+((yt-mu[:,None]*o)*d*t[:,None])@U.T
    js=[np.argmax(S.diagonal()),np.argmin(S.diagonal())]; acc=np.zeros((3,J)); T=[]
    for b in W:
        n=len(b); u=z(n)*math.sqrt(t); y=u+z(n)@L.T
        th=((y@(PP/c))*y).sum(1)-np.trace(PP@S)/c
        T.append(th); f=pred(y,np.maximum(th,0)); b0=pred(y,np.full(n,t)); a=pred(y,np.zeros(n))
        acc+=np.stack([((f-u)**2).sum(0),((b0-u)**2).sum(0),((a-u)**2).sum(0)])/N
    pr,ga=acc[0]-acc[1],acc[2]-acc[1]
    H=t/np.concatenate(T).std(); return H,R(H),pr.mean()/ga.mean(), pr[js[0]]/ga[js[0]], pr[js[1]]/ga[js[1]], (t/(t+1/np.mean(1/S.diagonal())))

import sys
law=sys.argv[1]
print(law,"| world J | h with actual sd(tau2^) | limit R(h) | simulated price/gain: all cohorts, noisiest, most precise")
for kind in("equal volumes","indep","regional+common"):
  for J,N in((30,60000),(100,40000),(300,10000)):
    for h in(.6,1.,1.6):
      r=run(J,kind,h,N,law,1. if law=="normal" else 2.3); print(f"{kind:16s}{J:4d} | {r[0]:.2f} | {r[1]:.2f} | {r[2]:.2f}  {r[3]:.2f}  {r[4]:.2f}",flush=True)
