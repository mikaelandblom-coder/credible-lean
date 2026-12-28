# S256, part C. Separate check of notes/estimated-correlation-proofs.md, sections 3 to 5, written by an agent that saw only the claims (labels C, D1-D3, E1-E3). Numerical check and search for counterexamples, no protocol. About 20 seconds.
"""Independent check of claims C, D1-D3, E1-E3 (second-moment algebra, enumeration, simulation). Seeded."""
import numpy as np, itertools, time
from math import log, comb, sqrt
from scipy.linalg import null_space
from scipy.stats import kurtosis
rng=np.random.default_rng(20261228); t0=time.time()
def hdr(s): print(f"\n=== {s}",flush=True)

# ---------- C: a data-only rule built from the T x T cross-cohort covariance matrix ----------
def rule(X):
    J,T=X.shape; B=null_space(np.ones((1,T))); mu=X.mean(0); Z=X-mu; M=Z.T@Z/(J-1)
    l,U=np.linalg.eigh(B.T@M@B); s=l[:-1].mean(); g=l[-1]-s; d=B@U[:,-1]
    vy=M.mean()
    if g < s*J**-0.4: g=k=0.; r=0.; b=0.; c=0.          # shock not detectable: ignore it
    else:
        k=d@M@np.ones(T)/T; r=min(k*k/g,max(vy-s/T,0)); b=k/(g+s); c=k/g
    tau=max(vy-s/T-r,0); W=s/T+(r*s/(s+g) if g>0 else 0); z=tau/(tau+W)
    m=mu.mean()-c*(d@mu)
    return m+z*(Z.mean(1)-b*(Z@d))
def bs(X):
    J,T=X.shape; Y=X.mean(1); v=X.var(1,ddof=1).mean()/T
    return Y.mean()+max(0,1-v/Y.var(ddof=1))*(Y-Y.mean())
def noise(kind,size):
    if kind=='n': return rng.standard_normal(size)
    if kind=='ln':                                     # lognormal, log-sd 1.2, standardized (skew ~ 11)
        q=1.2; x=np.exp(q*rng.standard_normal(size)); return (x-np.exp(q*q/2))/sqrt((np.exp(q*q)-1)*np.exp(q*q))
    if kind=='t': return rng.standard_t(2.5,size)/sqrt(5)   # infinite 4th moment
def sim(f,J,R,lam=1.,s2=.5,tau2=1.,sig2=1.,kind='n',lk='n',sdt=None):
    f=np.asarray(f,float);T=len(f);o=[]
    for _ in range(R):
        L=lam+sqrt(s2)*noise(lk,J); th=5+sqrt(tau2)*noise('n',J)
        e=sqrt(sig2)*noise(kind,(J,T))
        if sdt is not None: e=e*sdt
        X=th[:,None]+L[:,None]*f+e
        a=rule(X); b=bs(X); o.append([((a-th)**2).mean(),((b-th)**2).mean(),(a.mean()-th.mean())**2,(b.mean()-th.mean())**2])
    o=np.array(o); return o.mean(0),o.std(0)/sqrt(R)
def lim(f,s2=.5,tau2=1.,sig2=1.):
    f=np.asarray(f,float);T=len(f);G=((f-f.mean())**2).sum();h=f.mean()**2*s2
    W=sig2/T+h/(1+s2*G/sig2);W0=sig2/T+h; return tau2*W/(tau2+W),tau2*W0/(tau2+W0),W
hdr("C  algebra: W = 1/(1'(s2 ff'+sig2 I)^-1 1), 2000 random draws")
w=0
for _ in range(2000):
    T=rng.integers(2,9);f=rng.standard_normal(T)*10**rng.uniform(-2,2);s2=10**rng.uniform(-3,3);q=10**rng.uniform(-3,3)
    S=s2*np.outer(f,f)/q+np.eye(T); a=q/np.linalg.solve(S,np.ones(T)).sum(); w=max(w,abs(a/lim(f,s2,1,q)[2]-1))
print("max relative difference",w)
hdr("C  rule vs limit given f; columns: J, rule (se), limit, BS, BS bound, BS bound+lam^2 fbar^2, avg-level err^2 rule, BS")
F3=[1.5,.2,1.];F5=[2,.5,1,-.5,1.5]
sc=[("T=3 base",F3,{}),("T=5 base",F5,{}),("T=3 lam=0",F3,dict(lam=0.)),("T=3 lam=3",F3,dict(lam=3.)),("T=3 s2=.02",F3,dict(s2=.02)),
 ("T=3 no shock",[0,0,0],{}),("T=3 huge shock",[30,4,20],{}),("T=3 lognormal noise",F3,dict(kind='ln')),("T=3 t2.5 noise",F3,dict(kind='t')),
 ("T=3 lognormal noise+loadings",F3,dict(kind='ln',lk='ln')),("T=3 CONSTANT shock 1",[1,1,1],{}),
 ("T=3 one noisy year sd 3 (law differs)",F3,dict(sdt=np.array([1,1,3.]))),("T=3 noisy year, no shock",[0,0,0],dict(sdt=np.array([1,1,3.])))]
for n,f,kw in sc:
    L=lim(f,kw.get('s2',.5)); lb=kw.get('lam',1.)**2*np.mean(f)**2
    print(n)
    for J,R in((100,400),(1000,200),(10000,60)):
        m,s=sim(f,J,R,**kw); print(f"  {J:6d} {m[0]:.4f} ({s[0]:.4f}) {L[0]:.4f} | {m[1]:.4f} {L[1]:.4f} {L[1]+lb:.4f} | {m[2]:.5f} {m[3]:.4f}")
hdr("C  slow cases at J=1e6 (T=3), and s2 = J^-1/2 (not uniform); columns J, rule (se), limit, avg-level err^2 (se)")
for n,J,R,kw in (("lognormal",10**6,20,dict(kind='ln')),("t2.5",10**6,20,dict(kind='t')),("s2=.02",10**5,40,dict(s2=.02)),("s2=.02",10**6,12,dict(s2=.02)),
  ("s2=J^-.5",10**2,400,dict(s2=.1)),("s2=J^-.5",10**4,100,dict(s2=.01)),("s2=J^-.5",10**6,12,dict(s2=.001))):
    m,s=sim(F3,J,R,**kw); print(f"  {n:10s}{J:8d} {m[0]:.4f} ({s[0]:.4f}) {lim(F3,kw.get('s2',.5))[0]:.4f} | {m[2]:.4f} ({s[2]:.4f})",flush=True)
hdr("C  E W for normal shocks / (sig2/T) against 1+1/(T-3); shock ratio s2*phi/sig2 = 1, 100, 1e6")
for T in(3,4,5,10):
    f=rng.standard_normal((2000000,T)); fb=f.mean(1)**2; G=f.var(1)*T
    print(T,[f"{1+T*(q*fb/(1+q*G)).mean():.3f}" for q in(1,1e2,1e6)],"bound",1+1/(T-3) if T>3 else None)
hdr("C  serial correlation: AR(1) shock .7, ratio 100: E W/(sig2/T)")
for T in(4,5,10):
    n=400000;f=np.empty((n,T));f[:,0]=rng.standard_normal(n)
    for t in range(1,T): f[:,t]=.7*f[:,t-1]+sqrt(.51)*rng.standard_normal(n)
    print(T,round(1+T*(100*f.mean(1)**2/(1+100*f.var(1)*T)).mean(),3),"bound",round(1+1/(T-3),3))
hdr("C  random rare shock (prob .1/yr: 10, else 0, minus mean 1), T=5: all quiet years")
m,s=sim([-1]*5,10000,40); print("P(all quiet)=",.9**5,"avg-level err^2 (rule)",m[2],"cohort err",m[0],"claimed",lim([-1]*5)[0])
hdr("C  h unknown: exact error of average level with loadings KNOWN, flat m,h; and E2, flat m (ratio to lam^2 phi/T)")
def gls(J,T,lam,s2,phi,tau2,sig2,h):
    L=lam+sqrt(s2)*rng.standard_normal(J); N=J*T; big=1e7
    # observations X=(j,t): unknown vector (m,h,own_j,f_t)
    P=2+J+T; A=np.zeros((N,P)); i=0
    for j in range(J):
        for t in range(T): A[i,0]=1;A[i,1]=L[j]*h;A[i,2+j]=1;A[i,2+J+t]=L[j];i+=1
    pr=np.r_[1/big,1/big if h else 1.,np.full(J,1/tau2),np.full(T,1/phi)]
    H=np.diag(pr)+A.T@A/sig2; c=np.zeros(P);c[0]=1;c[1]=h*L.mean();c[2:2+J]=1/J
    return c@np.linalg.solve(H,c)/(L.mean()**2*phi/T)
print("h free:",min(gls(rng.integers(5,60),rng.integers(2,6),1.,10**rng.uniform(-2,1),10**rng.uniform(-1,1),1.,.5,1) for _ in range(100)))
print("E2, equal loadings:",min(gls(rng.integers(2,60),rng.integers(2,6),1.,0.,10**rng.uniform(-1,1),10**rng.uniform(-1,1),.5,0) for _ in range(100)))
print("h=0 known, unequal loadings (J=60,T=5):",gls(60,5,1.,1.,1.,1.,.5,0))

# ---------- D ----------
hdr("D1 exact expectation, random shares/variances")
def Sh(a): # matrix of quadratic form of Shat in R
    T=len(a);C=np.eye(T)-np.outer(np.ones(T),a);w=a*a/(1-2*a);return C.T@np.diag(w)@C/(1+w.sum())
w=0;neg=0;nbig=0;mind=9
for _ in range(20000):
    T=rng.integers(3,9);a=rng.dirichlet(np.full(T,rng.choice([.3,1,5])));V=10**rng.uniform(-3,3,T)
    if abs(a-.5).min()<1e-3 or a.min()<1e-3: continue
    Q=Sh(a); w=max(w,abs(np.trace(Q@np.diag(V))/(a*a@V)-1)); ev=np.linalg.eigvalsh(Q)[0]/np.abs(Q).max()
    if a.max()<.5: assert ev>-1e-9
    else: nbig+=1; neg+=ev<-1e-9; mind=min(mind,abs(1+(a*a/(1-2*a)).sum()))
print("max rel bias",w,"| a_max>1/2:",nbig,"cases, can be negative in",neg,"| min |denominator|",mind)
for a in([.5,.5],[.6,.4]):
    a=np.array(a);q=a*a/(1-2*a+1e-300*0) if a[0]!=.5 else None; print("T=2",a,"denominator",None if q is None else 1+q.sum(),"=> undefined")
a=np.array([.7,.1,.1,.1]);Q=Sh(a);R=rng.standard_normal((200000,4));q=np.einsum('ij,jk,ik->i',R,Q,R);print("a=.7,.1,.1,.1 normal equal V: P(Shat<0)=",(q<0).mean())
print("Violations, T=5 equal shares: E Shat / true error")
Q=Sh(np.full(5,.2))
for r in(.3,.6,-.3):
    S=r**abs(np.subtract.outer(range(5),range(5)));print("  AR(1)",r,round(np.trace(Q@S)/(S.sum()/25),3))
tr=np.arange(5)*.05;print("  trend 5%/yr, noise sd 10%:",round((np.trace(Q)*.01+tr@Q@tr)/(.01/5),3))
sh=np.linspace(.05,.5,5);mx=1+.5*sh;print("  mix shift, one cohort 5%->50% of volume, level +50%, noise sd 5%:",round((np.trace(Q)*.0025+mx@Q@mx)/(.0025/5),3))
hdr("D2 best linear total by matrix algebra / own total, against zbar")
lo=9;eq=0
for _ in range(3000):
    J=rng.integers(1,12);wj=10**rng.uniform(-3,3,J);t2=10**rng.uniform(-3,3);v=1/wj;s=wj/wj.sum()
    b=t2/(t2+v); known=(s*s*(t2-t2*b)).sum(); p=1/(t2+v); unk=known+((s*(1-b)).sum())**2/p.sum()
    # independent: numeric BLP / kriging system
    Kz=np.diag(t2+v);c=s*t2;kk=(s*s).sum()*t2-c@np.linalg.solve(Kz,c)
    M=np.block([[Kz,np.ones((J,1))],[np.ones((1,J)),np.zeros((1,1))]]);x=np.linalg.solve(M,np.r_[c,1.])[:J]
    uu=((x-s)**2*t2).sum()+(x*x*v).sum()
    own=(s*s*v).sum();zb=(s*b).sum();lo=min(lo,uu/own/zb);
    if known>1e-6*(s*s).sum()*t2: eq=max(eq,abs(kk/own/zb-1))
print("m unknown: min ratio/zbar",lo,"| m known: max |ratio/zbar-1|",eq)
hdr("D3 exact Var(s^2) by enumeration of discrete laws; and m KNOWN counterexample")
w=0
for _ in range(60):
    T=rng.integers(2,6);x=rng.standard_normal(3)*[1,3,20];p=rng.dirichlet([1,1,.3]);mu=p@x;va=p@(x-mu)**2
    if va<1e-6: continue
    ka=p@(x-mu)**4/va**2-3;E1=E2=0
    for c in itertools.product(range(3),repeat=int(T)):
        q=np.prod(p[list(c)]);s=x[list(c)].var(ddof=1);E1+=q*s;E2+=q*s*s
    w=max(w,abs((E2-E1**2)/va**2-(2/(T-1)+ka/T)))
print("max abs diff",w)
def imp(J,T,tau2,phi,sig2):
    e=sig2;a=e+J*phi;b=e+T*tau2;c=a+b-e;VA=2*a*a/(T-1);VU=2*c*c+VA+2*b*b/(J-1)+2*e*e/((J-1)*(T-1));return 1-VA/VU
print("m known: attainable variance / Var(s^2):",{(J,T):round(imp(J,T,.1,1.,1.),3) for J,T in((20,3),(200,5),(1000,2))})
for sg in(.5,1.,1.5):
    r=np.exp(sg*rng.standard_normal((1,)));k=np.exp(4*sg**2)+2*np.exp(3*sg**2)+3*np.exp(2*sg**2)-6;print(f" lognormal year sd-log {sg}: kappa {k:.1f}, rel sd at T=5: {sqrt(.5+k/5):.2f} (normal {sqrt(.5):.2f})")
# ---------- E ----------
hdr("E1 kurtosis of contaminated totals (1-p')P + p' delta_M, p' = 1.02 p; and years needed")
def mixk(mom,p,M): # raw moments mom[0..4] of P
    m=[(1-p)*mom[i]+p*M**i for i in range(5)];mu=m[1];v=m[2]-mu**2
    return (m[4]-4*mu*m[3]+6*mu**2*m[2]-3*mu**4)/v**2
for K in(1.2,3,6,10,30,100):
    p=(1-sqrt(1-4/(K+3)))/2;pp=min(1.02*p,(p+.5)/2); row=[mixk([1,0,1,2,40],pp,M) for M in(10.,1e2,1e4)]
    T=log(20)/-log(1-p);print(f"K={K}: p={p:.4f} kurtosis at M=10,100,1e4: {np.round(row,3)}  exact years {T:.1f}  3(K+1.5)={3*(K+1.5):.1f}  P(inf)>= at T=3,5,10: {[round(max(0,1-.05/(1-p)**t),3) for t in(3,5,10)]}")
hdr("E2 non-normal shocks, J=inf, phi=lam=1: MSE of a better rule against 1/T")
for T in(2,3,5,10):
    x=rng.exponential(size=(400000,T))-1; print(T,"1/T",round(1/T,3),"two-point +-1 midrange:",2.**(1-T),"exponential shock, min rule:",round(((x.min(1)+1-1/T)**2).mean(),4))
hdr("E3 P(next > max of past T)")
x=rng.standard_cauchy((400000,6));u=rng.integers(0,3,(400000,6))
print("T=5 bound",1/6,"cauchy",(x[:,5]>x[:,:5].max(1)).mean(),"3-point ties",(u[:,5]>u[:,:5].max(1)).mean(),"random walk exact",comb(10,5)/4**5)
z=rng.standard_normal((400000,6));print("trend .5 sd/yr",((z+.5*np.arange(6))[:,5]>(z+.5*np.arange(6))[:,:5].max(1)).mean(),
 "next-year sd doubled",(2*z[:,5]>z[:,:5].max(1)).mean())
g=np.empty_like(z);g[:,0]=z[:,0]
for t in range(1,6): g[:,t]=.7*g[:,t-1]+sqrt(.51)*z[:,t]
print("AR(1) .7",(g[:,5]>g[:,:5].max(1)).mean())
hdr("end")
