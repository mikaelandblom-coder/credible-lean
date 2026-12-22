# S203. The threshold h = 0.84 of S202: proof checks, a counterexample, and what a rule with an estimated h promises.
# Proofs: notes/worth-any-k.md. Run (each under a minute or so): python3 studies/runs/worth-limit.py limit|uniform|driver|rule
import os; os.environ["OPENBLAS_NUM_THREADS"]="1" if "driver" in __import__("sys").argv else "4"
import sys, math, numpy as np
from math import erf, exp, pi, sqrt
Phi=lambda x:.5*(1+erf(x/sqrt(2))); phi=lambda x:exp(-x*x/2)/sqrt(2*pi)
rho=lambda h:h*h*Phi(-h)+Phi(h)-h*phi(h)            # risk of the truncated fit, E(max(h+Z,0)-h)^2; R(h)=rho/h^2
R=lambda h:rho(h)/h/h
def riskc(h,c):                                      # risk of "use T=h+Z if T>c, else the average (0)"
    a=c-h; return h*h*Phi(a)+(1-Phi(a))+a*phi(a)
def root(f,lo,hi):
    s=f(lo)>0
    for _ in range(80):
        m=(lo+hi)/2; lo,hi=(m,hi) if (f(m)>0)==s else (lo,m)
    return lo
rng=np.random.default_rng(7)
def draw(law,shape):
    if law=="normal": return rng.standard_normal(shape)
    return rng.gamma(.5,1,shape)*2**.5-.5*2**.5      # skewness 2.8, excess kurtosis 12

def limit():
    hs=root(lambda h:R(h)-1,.3,2); print("h* = %.4f"%hs)
    assert abs(riskc(1.3,0)-rho(1.3))<1e-12
    H=np.arange(0,8,.01); best=np.array([min(h*h,rho(h)) for h in H])
    print("cut-off c | beats 'always fit' only for h < | largest risk (at h) | largest regret against the better of fit and average | risk at h = 0, .5, 1, 1.5, 2, 3")
    for c in (0,.25,.5,hs,1.28,1.645,2,hs+1.645):
        r=np.array([riskc(h,c) for h in H]); hc=root(lambda h:riskc(h,c)-rho(h),1e-6,c/2+1e-3) if c else float('nan')
        print("%5.2f | %.2f | %.2f (%.1f) | %.2f |"%(c,hc,r.max(),H[r.argmax()],(r-best).max())," ".join("%.2f"%riskc(h,c) for h in(0,.5,1,1.5,2,3)))
    print("average, risk h^2:                       "," ".join("%.2f"%(h*h) for h in(0,.5,1,1.5,2,3)))
    g=[(max(riskc(h,c)-min(h*h,rho(h)) for h in np.arange(0,6,.02)),c) for c in np.arange(0,2,.02)]
    print("cut-off with the smallest largest regret: c = %.2f, regret %.3f"%(min(g)[1],min(g)[0]))

class World:                                         # y = tau*u + L zeta; P at tau2=0; fits through the eigenbasis of P
    def __init__(s,L):
        s.L=L; J=len(L); s.J=J; S=L@L.T; one=np.ones(J); Si=np.linalg.inv(S); w=Si@one
        s.P=Si-np.outer(w,w)/w.sum(); s.S=S; s.w=w/w.sum(); s.lam,s.U=np.linalg.eigh(s.P); s.lam=np.maximum(s.lam,0)
        s.c=(s.lam**2).sum(); s.kappa=s.lam[-1]**2/s.c; s.SP=S@s.P@s.U; s.trPS=s.lam.sum()
    def tau2(s,h,k4):
        t=0.
        for _ in range(60):
            M=np.hstack([sqrt(t)*np.eye(s.J),s.L]); PM=s.U.T@M*s.lam[:,None]/sqrt(s.c); BB=PM@PM.T
            sd=sqrt(2*(BB**2).sum()+(k4*(PM**2).sum(0)**2).sum()); 
            if abs(h*sd-t)<1e-7*max(sd,t): break
            t=h*sd
        return t,sd
    def run(s,t,law,N,cols):                         # squared distances to the best rule, MSE differences, for cohorts cols
        out=np.zeros((4,len(cols))); n0=max(1,N*s.J//6000000); that=[]
        C=s.SP[cols]                                 # (Sigma P U)_j.
        for b in np.array_split(np.arange(N),n0):
            u=sqrt(t)*draw(law,(len(b),s.J)); y=u+draw(law,(len(b),s.J))@s.L.T
            q=(y@s.U)*s.lam; th=(q*q).sum(1)/s.c-s.trPS/s.c; that.append(th)
            tp=np.maximum(th,0); g=lambda tt:tt[:,None]*((q/(1+tt[:,None]*s.lam))@C.T) if tt.ndim else None
            fh=tp[:,None]*((q/(1+tp[:,None]*s.lam))@C.T); f0=t*((q/(1+t*s.lam))@C.T)
            avg=(y@s.w)[:,None]; e0=avg+f0-u[:,cols]
            out+=np.stack([((fh-f0)**2).sum(0),(f0**2).sum(0),(2*(fh-f0)*e0).sum(0),(-2*f0*e0).sum(0)])/N
        return out,np.concatenate(that).std()

def uniform():                                       # normal data: per-cohort ratios approach R(h) at rate about sqrt(kappa)
    print("normal | world J kappa | h | R(h) | squared-distance ratio, smallest and largest over 12 cohorts (extremes of the variance incl.)")
    for J,N in((100,60000),(400,16000),(1600,4000)):
        for kind in("volumes 1:30","volumes 1:30 + unequal shock + regions"):
            v=np.exp(rng.uniform(0,math.log(30),J)); v/=v.mean(); L=np.diag(v**-.5)
            if "shock" in kind:
                l=rng.uniform(.3,1,J); r=rng.integers(0,5,J)
                L=np.linalg.cholesky(L@L+.3*np.outer(l,l)+.3*(r[:,None]==r[None,:]))
            W=World(L); o=np.argsort(np.diag(W.S)); cols=np.unique(o[np.linspace(0,J-1,12).astype(int)])
            for h in(.84,1.5):
                t,sd=W.tau2(h,0); a,_=W.run(t,"normal",N,cols); q=a[0]/a[1]
                print(f"{kind:40s}{J:5d} {W.kappa:.4f} | {h} | {R(h):.2f} | {q.min():.2f} {q.max():.2f}  mean {q.mean():.2f}",flush=True)

def job(a):                                           # driver world, reduced to y_0, two class means and the within-class sums of squares
    # y_0 = zeta_0; odd i: y_i = zeta_i - c*zeta_0 with skewed zeta_i; even i: y_i = zeta_i normal; c = sqrt(cc/J)
    J,cc,law,h,N,seed=a; rng=np.random.default_rng(seed); m=J//2; c=sqrt(cc/J)
    B=np.zeros((3,3)); # basis e0,odd,even ; cov Sigma3
    l=np.array([1,-c*sqrt(m),0]); S=np.outer(l,l)+np.diag([0,1,1]); o=np.array([1,sqrt(m),sqrt(m)])
    Si=np.linalg.inv(S); w=Si@o; P=Si-np.outer(w,w)/(o@w); lam,U=np.linalg.eigh(P); lam=np.maximum(lam,0)
    trP=lam.sum()+2*(m-1); C=(lam**2).sum()+2*(m-1); kap=lam[-1]**2/C
    b=(S@P@U)[0]
    k4=12. if law else 0.; k3=8**.5 if law else 0.
    t=0.
    for _ in range(60):
        L3=np.linalg.cholesky(S+1e-12*np.eye(3)); K=S+t*np.eye(3); T=np.trace(P@P@K@P@P@K)+2*(m-1)*(1+t)**2
        d=((m-1)/m+((P@P)[1,1])/m)/C; sd=sqrt(2*T/C**2+k4*m*d*d); t=h*sd
    a_odd=(U@(b*lam))[1]/sqrt(m); v=sqrt((b*lam)@(U.T@(S+t*np.eye(3))@U)@(b*lam)); r=k3*m*a_odd*d/v/sd
    acc=np.zeros(6)
    ch=max(1,2000000//J); n=0
    while n<N:
        z0=rng.standard_normal(ch); 
        e=(rng.gamma(.5,1,(ch,m))*2**.5-.5*2**.5) if law else rng.standard_normal((ch,m))
        yo=e+sqrt(t)*rng.standard_normal((ch,m)); mo=yo.mean(1); so=((yo-mo[:,None])**2).sum(1)
        me=rng.standard_normal(ch)*sqrt((1+t)/m); se=(1+t)*rng.chisquare(m-1,ch)
        y0=z0+sqrt(t)*rng.standard_normal(ch)
        y=np.stack([y0,(mo-c*z0)*sqrt(m),me*sqrt(m)],1); q=(y@U)*lam
        th=((q*q).sum(1)+so+se-trP)/C; tp=np.maximum(th,0); X=q@b
        f=tp*((q/(1+tp[:,None]*lam))@b); f0=t*((q/(1+t*lam))@b)
        acc+=[((f-f0)**2).sum(),(f0**2).sum(),((tp-t)**2*X*X).sum(),(X*X).sum(),(th*X*X).sum(),(th*X).sum()]; n+=ch
    return kap,t,sd,r,v,acc/n
def driver():                                        # counterexample: cohort 0's correction is spread over many skewed errors
    from multiprocessing import Pool
    print("J | law of half the cohorts | kappa | corr(tau2^, X_0) formula, simulated | limit | linear part (s.e.) | squared-distance ratio, cohort 0;  h = 0.84")
    z=np.linspace(-9,9,20001); h=.84; f=(np.maximum(h+z,0)-h)**2*np.exp(-z*z/2)/sqrt(2*pi)*(z[1]-z[0])
    for J,N in((2500,40000),(20000,24000),(100000,20000)):
        for law in(0,1):
            with Pool(4) as p: Q=p.map(job,[(J,12,law,h,N//4,s) for s in range(4)])
            kap,t,sd,r,v=Q[0][:5]; a=np.mean([x[5] for x in Q],0); se=np.std([x[5][2]/x[5][3]/t**2 for x in Q],ddof=1)/2
            print("%6d | %s | %.4f | %.2f, %.2f | %.2f | %.2f (%.2f) | %.2f"%(J,("normal","skewed")[law],kap,r,a[5]/v/sd,(f.sum()+r*r*(f*(z*z-1)).sum())/h/h,a[2]/a[3]/t**2,se,a[0]/a[1]),flush=True)

def rule():                                          # independent cohorts, estimated h: always fit, switch, average
    print("mean squared distance to the best rule, in units of sd^2 x mean square of the correction (limit: h^2, rho(h), riskc(h,c))")
    print("law J h | average | always fit | switch at 0.84, normal s.e. | switch at 0.84, robust s.e. | switch at 2.49, robust | limits: avg fit sw.84 sw2.49 | median robust s.e./sd")
    for law,k4 in(("normal",0),("skewed",12)):
        for J,N in((30,40000),(100,20000),(300,8000)):
            v=np.exp(rng.uniform(0,math.log(10),J)); v/=v.mean(); s2=1/v; W=World(np.diag(s2**.5))
            Ad=np.diag(W.P@W.P)/W.c
            for h in(0.,.5,1.,2.):
                t,sd=W.tau2(h,k4); r=np.zeros(5); m=0; rs=[]
                for b in np.array_split(np.arange(N),max(1,N*J//3000000)):
                    y=sqrt(t)*draw(law,(len(b),J))+draw(law,(len(b),J))*s2**.5
                    q=(y@W.U)*W.lam; th=((q*q).sum(1)-W.trPS)/W.c; tp=np.maximum(th,0)
                    g=lambda tt:tt[:,None]*((q/(1+tt[:,None]*W.lam))@W.SP.T)
                    f0=g(np.full(len(b),t)); fh=g(tp); X=q@W.SP.T; m+=(X**2).sum()/N/J
                    lamk=W.lam**2/W.c; seN=np.sqrt(2*((W.lam[None]*(1+tp[:,None]*W.lam))**2).sum(1))/W.c
                    d=y-(y@W.w)[:,None]; seR=np.sqrt(((Ad*(d*d-s2-tp[:,None]))**2).sum(1)); rs.append(seR)
                    a=(f0**2).sum(1); f=((fh-f0)**2).sum(1)
                    for i,x in enumerate((a,f,np.where(th>.84*seN,f,a),np.where(th>.84*seR,f,a),np.where(th>2.485*seR,f,a))): r[i]+=x.sum()/N/J
                r/=m*sd*sd
                print(f"{law:7s}{J:4d} {h} | "+" | ".join("%.2f"%x for x in r)+" | "+" ".join("%.2f"%x for x in(h*h,rho(h),riskc(h,.84),riskc(h,2.485)))+" | %.2f"%(np.median(np.concatenate(rs))/sd),flush=True)
if __name__=="__main__": {"limit":limit,"uniform":uniform,"driver":driver,"rule":rule}[sys.argv[1]]()
