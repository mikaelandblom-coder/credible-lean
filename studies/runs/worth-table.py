# S207. Is the fitted rate worth it when the whole noise covariance table is estimated? Proofs: notes/worth-estimated-table.md.
# Normal data, cohort means y ~ N(mu 1, Sigma + tau2 I), table n*S ~ Wishart(n, Sigma) independent of y, n = T - 1.
# Run: python3 studies/runs/worth-table.py moments|fixed|limit|typical0|typical3|factor
import os; os.environ["OPENBLAS_NUM_THREADS"]="1"
import sys, numpy as np
from math import erf, exp, pi, sqrt
rng=np.random.default_rng(11)
def wish(L,n,R):                                  # R tables, mean L L'
    X=rng.standard_normal((R,n,len(L)))@L.T
    return np.swapaxes(X,1,2)@X/n
def blup(S,t,y):                                  # BLUP of the levels with table S (R,J,J), level variance t (R,); also returns the average
    J=S.shape[-1]; K=S+t[:,None,None]*np.eye(J); one=np.ones((len(S),J))
    s=np.linalg.solve(K,np.stack([one,y],2)); m=s[:,:,1].sum(1)/s[:,:,0].sum(1)
    return m[:,None]+t[:,None]*(s[:,:,1]-m[:,None]*s[:,:,0]), m
def tau(y,S):                                     # unbiased: spread of the y, minus its noise; weights do not use the table
    J=y.shape[1]; return y.var(1,ddof=1)-(np.trace(S,axis1=1,axis2=2)-S.sum((1,2))/J)/(J-1)
def P(S):
    Si=np.linalg.inv(S); w=Si.sum(-1); return Si-w[...,:,None]*w[...,None,:]/w.sum(-1)[...,None,None]

def moments():                                    # Lemma: slope and square of the correction, any Sigma, at fixed table size
    for J,n in((5,20),(10,30),(10,60)):
        B=rng.standard_normal((J,J)); Sig=B@B.T/J+np.eye(J)+.5; L=np.linalg.cholesky(Sig); p=J-1
        S=wish(L,n,60000); Ph=P(S); G=S@Ph@Ph; P0=P(Sig); G0=Sig@P0@P0; v0=1/np.linalg.inv(Sig).sum()
        C=Sig                                     # tau2 -> 0
        a=np.einsum('rij,jk,ik->ri',G,C,G0).mean(0)/np.einsum('ij,jk,ik->i',G0,C,G0)
        q=np.einsum('rij,jk,rik->ri',G,C,G).mean(0); v=np.einsum('ij,jk,ik->i',G0,C,G0)
        c2=n*n*(n-1)/((n-p)*(n-p-1)*(n-p-3))
        w=np.linalg.inv(S).sum(-1); w/=w.sum(-1,keepdims=True); d=(np.einsum('ri,ij,rj->r',w,Sig,w).mean()/v0-1)
        extra=q-c2*v
        print("J=%d n=%d | slope/exact %.3f..%.3f | square minus c2 v^2: same for all cohorts? %.4f..%.4f (v^2 %.3f..%.3f) | cost of table average/v0 %.4f, exact %.4f"%(J,n,*(lambda r:(r.min(),r.max()))(a*(n-J)/n),extra.min(),extra.max(),v.min(),v.max(),d,(J-1)/(n-J)))

Phi=lambda x:.5*(1+erf(x/sqrt(2))); phi=lambda x:exp(-x*x/2)/sqrt(2*pi)
def thr(g):                                       # E(h+Z)+^2 = 2h(1-g)^2 E(h+Z)+
    f=lambda h:(h*h+1)*Phi(h)+h*phi(h)-2*h*(1-g)**2*(h*Phi(h)+phi(h))
    if 2*(1-g)**2<=1: return float('inf')
    lo,hi=0,1e3
    for _ in range(100):
        m=(lo+hi)/2; lo,hi=(m,hi) if f(m)>0 else (lo,m)
    return lo
def limit():                                      # independent equal cohorts, tau2 = h sd; against the average with the same table
    print("limit thresholds h*(g):"," ".join("%.2f:%.2f"%(g,thr(g)) for g in(0,.05,.1,.15,.2,.25,.28,.29,.3)))
    print("excess of rule over table average / (tau^4 v^2); <0 = fit better. raw fit | corrected by (1-g)^2 | limits")
    for J in(50,200):
        for g in(.1,.2,.4):
            n=round(J/g); R=4000 if J==50 else 600
            for h in(.84,1.5,3):
                s=sqrt(2/(J-1)); 
                for _ in range(50): s=sqrt(2*(1+h*s)**2/(J-1)+2/n/(J-1))
                t2=h*s; S=wish(np.eye(J),n,R); y=rng.standard_normal((R,J))*sqrt(1+t2)
                t=np.maximum(tau(y,S),0); f,_=blup(S,t,y); m=blup(S,0*t,y)[0]; b,_=blup(np.broadcast_to(np.eye(J),(R,J,J)),0*t+t2,y)
                k=(1-g)**2; u=t2*t2
                e=[((r-b)**2-(m-b)**2).mean(1)/u for r in(f,m+k*(f-m))]
                A1=h*Phi(h)+phi(h); A2=(h*h+1)*Phi(h)+h*phi(h)
                L=[(A2/(1-g)**3-2*h*A1/(1-g))/h/h,(1-g)*(A2-2*h*A1)/h/h]
                print("J=%3d n=%4d g=%.1f h=%.2f | %6.2f +- %.2f | %6.2f +- %.2f | %6.2f %6.2f"%(J,n,g,h,e[0].mean(),e[0].std()/R**.5,e[1].mean(),e[1].std()/R**.5,*L))

def typical(kind):
    print("noise:",kind,"| volumes 1:10 | mean MSE over cohorts / MSE of the best rule")
    print(" J   T    z | equal avg | vol avg | table avg | fit, whole table | table halfway to diagonal | BS on the diagonal (own tau2) | diagonal, unbiased tau2")
    for J in(6,10,30):
        v=np.geomspace(1,10,J); sd=v**-.5; sd/=sqrt((sd**2).mean())
        if kind=="independent": C=np.eye(J)
        elif kind=="equal 0.3": C=.7*np.eye(J)+.3
        else:
            l=np.linspace(.2,.9,J)[rng.permutation(J)]; C=np.outer(l,l); np.fill_diagonal(C,1)
        Sig=C*np.outer(sd,sd); L=np.linalg.cholesky(Sig); own=np.trace(Sig@(np.eye(J)-1/J))/(J-1)
        for T in(5,10,20,60):
            n=T-1; R=6000 if J<30 else 2500
            for z in(.1,.3,.6):
                t2=z/(1-z)*own; S=wish(L,n,R); y=rng.standard_normal((R,J))@L.T+sqrt(t2)*(th:=rng.standard_normal((R,J)))
                BS=np.broadcast_to(Sig,(R,J,J)); b,_=blup(BS,np.full(R,t2),y)
                K=Sig+t2*np.eye(J); Pk=P(K); best=(t2-t2*t2*np.diag(Pk)).mean()+0  # MSE of BLUP: contrasts part
                Ki=np.linalg.inv(K); v0=1/Ki.sum(); best=np.mean(t2-t2*t2*np.diag(Ki)+v0*(1-t2*Ki.sum(1))**2)
                D=S*np.eye(J); fl=1e-6
                t=np.maximum(tau(y,S),fl); tb=np.maximum(tau(y,D),fl)
                rules=[np.repeat(y.mean(1)[:,None],J,1),np.repeat((y@(v/v.sum()))[:,None],J,1),blup(S,np.full(R,fl),y)[0] ,blup(S,t,y)[0],blup((S+D)/2,t,y)[0],blup(D,tb,y)[0],blup(D,t,y)[0]]
                print("%2d %3d  %.1f |"%(J,T,z)," | ".join("%6.2f"%(1+((r-b)**2).mean()/best) for r in rules))
def m1(t,g): b=t+1-g; return 2/(b+sqrt(b*b+4*g*t))  # limit of tr(S+t)^-1/J, Sigma = I, J/n -> g (Marchenko-Pastur)
def m2(t,g): e=1e-5*t; return (m1(t-e,g)-m1(t+e,g))/2/e
def bis(f,lo,hi):                                 # f(lo)>0>f(hi)
    for _ in range(80):
        m=sqrt(lo*hi); lo,hi=(m,hi) if f(m)>0 else (lo,m)
    return lo
def fixed():                                      # tau2 fixed, J -> infinity, equal independent cohorts (noise variance 1)
    print("z the cohorts must exceed for the fit to beat the average, with INFINITELY many cohorts; REML-type estimate when the truth is 0, as z")
    for g in(.1,.2,.29,.3,.35,.4,.5,.75,1,1.5,2,4,8):
        f=lambda t:(1+t)*m2(t,g)-2*m1(t,g); t=0 if f(1e-3)<0 else bis(f,1e-3,1e3)
        r=bis(lambda t:m2(t,g)-m1(t,g),1e-4,1e3)
        print("J/n=%.2f (periods per cohort %.2f) | z* = %.3f | false z = %.3f"%(g,1/g,t/(1+t),r/(1+r)))
    print("check, J=400: excess of fit over average / tau^4: simulated | formula")
    J=400
    for g in(.2,.5,2):
        for z in(.2,.4,.6):
            t2=z/(1-z); n=round(J/g); e=[]
            for _ in range(8):
                S=wish(np.eye(J),n,1); y=rng.standard_normal((1,J))*sqrt(1+t2); b=z*(y-y.mean()); f,_=blup(S,np.array([t2]),y)
                e.append((((f-y.mean()-b)**2).mean()-(b**2).mean())/t2**2)
            print("J/n=%.1f z=%.1f | %.2f +- %.2f | %.2f"%(g,z,np.mean(e),np.std(e)/8**.5,(1+t2)*m2(t2,g)-2*m1(t2,g)))
    print("why the small-tau limit is slow: E over tau-hat at finite J from the same formula (h, J/n=0.2; limits in 'limit')")
    x=np.linspace(-6,6,4001); w=np.exp(-x*x/2); w/=w.sum()
    for J in(50,200,1000,10**4,10**6):
        s=sqrt(2/J*1.2); o=[]
        for h in(.84,1.5,3):
            T=np.maximum((h+x)*s,1e-12); q=np.array([t*t*(1+h*s)*m2(t,.2)-2*t*h*s*m1(t,.2) for t in T]); o.append((w*q).sum()/(h*s)**2)
        print("J=%d |"%J," ".join("%6.2f"%v for v in o))
    print("bias of the weighted spread y'P^2y with the estimated table, tau2=0, any Sigma: ratio to its supposed mean, simulated | exact")
    for J,n in((6,19),(10,30),(10,59)):
        B=rng.standard_normal((J,J)); Sig=B@B.T/J+np.eye(J)+.5; S=wish(np.linalg.cholesky(Sig),n,40000); Ph=P(S); p=J-1
        print("J=%d n=%d | %.3f | %.3f"%(J,n,np.einsum('ij,rjk,rki->r',Sig,Ph,Ph).mean()/np.trace(Ph,axis1=1,axis2=2).mean(),n*(n-1)/((n-p)*(n-p-3))))
{"fixed":fixed,"moments":moments,"limit":limit,"typical0":lambda:typical("independent"),"typical3":lambda:typical("equal 0.3"),"factor":lambda:typical("one factor, loadings .2 to .9")}[sys.argv[1]]()
