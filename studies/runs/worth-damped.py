# S208. A damped estimated noise table: when does the fitted rate beat the average, and which damping is best?
# Proofs: notes/worth-damped-table.md. Setting of S207 (worth-table.py): cohort means y ~ N(mu 1, K), K = Sigma + t I (t = tau2),
# table n*S ~ Wishart(n, Sigma) independent of y, n = T - 1. Working table: theta*S + (1-theta)*diag(S) + t I. P = its contrast matrix.
# Fit = average + t*P*y. "excess" = (MSE of the fit - MSE of the average) summed over cohorts; below 0: the fit wins.
# Run: python3 studies/runs/worth-damped.py check|loo|border|best|summary|rules0|rules3|rulesf|ruless
import os; os.environ["OPENBLAS_NUM_THREADS"]="1"
import sys, numpy as np
from math import sqrt
rng=np.random.default_rng(208)
def contr(J): return np.linalg.qr(np.c_[np.ones(J),np.eye(J)[:,1:]])[0][:,1:]
def wish(L,n,R): X=rng.standard_normal((R,n,len(L)))@L.T; return np.swapaxes(X,1,2)@X/n
def damp(S,th): return th*S+(1-th)*S*np.eye(S.shape[-1])
def PK(Kh,U): return U@np.linalg.inv(U.T@Kh@U)@U.T            # contrast matrix of a working covariance
def world(kind,J,r=.3):
    if kind=="independent": return np.eye(J)
    if kind=="equal": return (1-r)*np.eye(J)+r
    l=np.linspace(.2,.9,J)[rng.permutation(J)] if kind=="factor" else sqrt(r)*np.where(np.arange(J)%2,1.,-1.)
    if kind=="blocks": g=np.arange(J)//5; C=r*(g[:,None]==g[None]); C=C.astype(float)
    elif kind=="chain": C=r**abs(np.subtract.outer(np.arange(J),np.arange(J))).astype(float)
    else: C=np.outer(l,l)
    np.fill_diagonal(C,1); return C
def limit(Sig,n,t,th,U):                                       # large-J, large-n formula for the excess / t^2, any Sigma (deterministic equivalent)
    S=U.T@Sig@U; A=U.T@np.diag((1-th)*np.diag(Sig)+t)@U; K=S+t*np.eye(len(S)); d=0.
    for _ in range(300):
        G=np.linalg.inv(th/(1+th*d)*S+A); e=np.trace(S@G)/n
        if abs(e-d)<1e-10: break
        d=e
    a=th/(1+th*d); SG=S@G; q1=np.trace(SG@K@G); q2=np.trace(SG@SG); b=a*a*q1/(n-a*a*q2)
    return np.trace(G@K@G)+b*np.trace(G@SG)-2*np.trace(G)
def gold(f,lo=0.,hi=1.):
    x=np.linspace(lo,hi,21); i=int(np.argmin([f(v) for v in x])); lo,hi=x[max(i-1,0)],x[min(i+1,20)]
    for _ in range(14):
        a,b=lo+.382*(hi-lo),lo+.618*(hi-lo); lo,hi=(lo,b) if f(a)<f(b) else (a,hi)
    m=(lo+hi)/2; return min((f(v),v) for v in(m,x[i]))[1]
app=lambda r,n: r*r/(r*r+(1-r*r)**2/n) if r else 0.            # the app's rule at the average correlation r

def check():
    bad=0; worst=-9.; far=0.
    for _ in range(4000):                                      # exact identity and Theorem 1, random worlds, random (wrong) tables, any average
        J=int(rng.integers(2,8)); B=rng.standard_normal((J,J)); Sig=B@B.T/J*rng.exponential(); C=rng.standard_normal((J,J)); V=C@C.T/J+.01*np.eye(J)
        t,u=rng.exponential(size=2); K=Sig+t*np.eye(J); P=PK(V+u*np.eye(J),contr(J)); a=rng.standard_normal(J); a/=a.sum(); I=np.eye(J)
        D=np.outer(np.ones(J),a)+u*P; mse=lambda D: np.trace(D@K@D.T)-2*t*np.trace(D)+J*t
        ex=mse(D)-mse(np.outer(np.ones(J),a)); f=u*u*np.trace(P@K@P)-2*u*t*np.trace(P); far=max(far,abs(ex-f)/(1+abs(f)))
        U=contr(J); top=np.linalg.eigvals(np.linalg.solve(U.T@(V+u*I)@U,U.T@K@U)).real.max()      # largest true/working variance of a difference
        if top<=2*t/u: worst=max(worst,ex); bad+=ex>1e-9
    print("identity: largest relative error %.1e | true variance of every difference <= 2t/t' times the working one: fit loses in %d cases, largest excess %.4f"%(far,bad,worst))
    print("large-portfolio formula against simulation, excess / tr(Kc^-1) (best possible: -1)")
    ths=(0,.3,.5,1)
    for kind,J,n in(("equal",30,19),("equal",100,40),("factor",30,59),("signed",30,19)):
        S=world(kind,J); U=contr(J); t=.25; Kc=U.T@S@U+t*np.eye(J-1); nm=np.trace(np.linalg.inv(Kc)); W=wish(np.linalg.cholesky(S),n,200); o=[]
        for th in ths:
            G=np.linalg.inv(U.T@(damp(W,th)+t*np.eye(J))@U); o.append((np.einsum('rij,jk,rki->',G,Kc,G)-2*np.einsum('rii->',G))/200/nm)
        print("%8s J=%3d n=%2d | theta"%(kind,J,n),ths,"| sim"," ".join("%6.3f"%x for x in o),"| formula"," ".join("%6.3f"%(limit(S,n,t,th,U)/nm) for th in ths))

def loo():
    print("leave-one-period-out criterion: its mean against the true mean excess of a table from n-1 periods (excess / t^2), theta 0, .5, .9")
    for kind,J,T in(("equal",6,12),("factor",6,12),("signed",10,20)):
        S0=world(kind,J)*np.outer(*[np.linspace(.6,1.4,J)]*2); L=np.linalg.cholesky(S0); U=contr(J); t=.3; a=[]; b=[]
        for _ in range(3000): a.append(cv(rng.standard_normal((T,J))@L.T*sqrt(T),t,U,1)[[0,5,9]])
        W=wish(L,T-2,30000)
        for th in(0,.5,.9):
            G=np.linalg.inv(U.T@(damp(W,th)+t*np.eye(J))@U); b.append((np.einsum('rij,jk,rki->',G,U.T@S0@U+t*np.eye(J-1),G)-2*np.einsum('rii->',G))/len(W))
        a=np.array(a); print("%6s J=%2d T=%2d | criterion"%(kind,J,T)," ".join("%6.3f+-%.3f"%q for q in zip(a.mean(0),a.std(0)/len(a)**.5)),"| truth"," ".join("%6.3f"%x for x in b))

def summary():                                                 # reads worth-damped.out.txt
    k=None; rows=[]
    for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"worth-damped.out.txt")):
        if l.startswith("noise:"): k=l.split()[1]
        elif k and l[:2].strip().isdigit(): p=l.split("|"); rows.append((k,int(l.split()[1]),float(l.split()[2]),*[float(x) for x in p[1:7]],float(p[7].split()[0])))
    nm=("average","theta 1","1/2","0","app","l-o-p-o")
    print("excess over the best fixed theta, % of its MSE: mean / largest over 36 cases per noise world | cases where the rule beats the volume average")
    for w in("independent","equal","factor","signed"):
        q=[r for r in rows if r[0]==w]; print("%12s |"%w," | ".join("%s %.1f / %.0f, %d"%(nm[i],100*np.mean([r[3+i]/r[9]-1 for r in q]),100*max(r[3+i]/r[9]-1 for r in q),sum(r[3+i]<r[3] for r in q)) for i in range(1,6)))
    print("beats the volume average, by z (48 cases each):"," | ".join("z=%.1f: "%z+", ".join("%s %d"%(nm[i],sum(r[3+i]<r[3] for r in rows if r[2]==z)) for i in range(1,6)) for z in(.1,.3,.6)))

def m1(t,g): b=t+1-g; return 2/(b+sqrt(b*b+4*g*t))
def m2(t,g): e=1e-5*t; return (m1(t-e,g)-m1(t+e,g))/2/e
def border():
    print("independent equal cohorts, variances known, J -> inf: z above which the damped fit beats the average | last column: bound 1 - 1/(2 theta), every J/n")
    gs=(.2,.5,1,2,4,20,200)
    print("theta | J/n ="," ".join("%5s"%g for g in gs))
    for th in(1,.9,.8,.7,.6,.5):
        o=[]
        for g in gs:
            f=lambda t:(1+t)*m2((1-th+t)/th,g)/th-2*m1((1-th+t)/th,g); lo,hi=1e-4,50.
            if f(lo)<0: o.append(0.); continue
            for _ in range(60): m=sqrt(lo*hi); lo,hi=(m,hi) if f(m)>0 else (lo,m)
            o.append(lo/(1+lo))
        print(" %.1f  |      "%th," ".join("%5.3f"%x for x in o),"| %.3f"%(max(0,1-1/(2*th))))
    print("few periods T, J -> inf, each cohort's variance estimated, equal correlation r: border in z by theta; largest theta safe for every z; best theta at z = 0+, .1, .3, .6; app")
    N=400000
    for r in(0,.3):
        for T in(5,6,10,20,60):
            n=T-1; d=rng.chisquare(n,N)/n; ex=lambda t,th:((1-r+t)/((1-th)*d+t)**2-2/((1-th)*d+t)).mean(); o=[]
            for th in(0,.3,.5,.8):
                lo,hi=1e-3,50.
                if ex(lo,th)<0: o.append(0.); continue
                for _ in range(30): m=sqrt(lo*hi); lo,hi=(m,hi) if ex(m,th)>0 else (lo,m)
                t=lo; o.append(t/(t+1))
            s=max(0,1-(1-r)*n/(2*(n-4))) if n>4 else 0; b0=max(0,1-(1-r)*n/(n-4)) if n>4 else 0
            print("r=%.1f T=%2d | theta 0 .3 .5 .8:"%(r,T)," ".join("%.2f"%x for x in o),"| safe %.2f%s | best %.2f"%(s,"" if n>4 and 1-(1-r)*n/(2*(n-4))>=0 else " (none)",b0)," ".join("%.2f"%gold(lambda th:ex(z/(1-z),th),0,.999) for z in(.1,.3,.6)),"| app %.2f"%app(r,n))

def best():
    print("equal correlation .3, variances known, J -> inf: best theta by J/n")
    for z in(.1,.3,.6):
        t=z/(1-z); f=lambda th,g:(lambda c,s:(.7+t)*m2(s,g)/c**2-2*m1(s,g)/c)(.7*max(th,1e-6),(1-th+t)/(.7*max(th,1e-6)))
        print("z=%.1f |"%z," ".join("J/n=%g: %.2f"%(g,gold(lambda x:f(x,g),.001,1)) for g in(.05,.2,.5,1,2,5,20,200,2000)))
    print("best theta from the large-portfolio formula, equal variances known | same J/n and same average SQUARED correlation in each block")
    print("average square .09 | world: average correlation, share of a common factor | best theta at z = .1 .3 .6 | app's rule at the average correlation | gain kept by: app, 1/2, theta=0 (share of the best theta's, z = .3)")
    for J,n in((30,59),(30,19),(30,9),(100,19)):
        for kind in("equal","signed","random","blocks"):
            if kind=="random":                                 # no structure: random correlations, average square as close to .09 as positive definiteness lets it
                X=rng.standard_normal((J,J//3)); S=X@X.T; s=np.sqrt(np.diag(S)); S=S/np.outer(s,s); q=(S**2).sum()/J/(J-1)-1/(J-1); S=np.eye(J)+(S-np.eye(J))*min(1,sqrt(.09/q))
            elif kind=="blocks": g=np.arange(J)//(J//3); S=.9*(sqrt(.09*(J-1)/(J//3-1))/.9)*(g[:,None]==g[None]); np.fill_diagonal(S,1)
            else: S=world(kind,J)
            U=contr(J); off=(S.sum()-J)/J/(J-1); q=((S**2).sum()-J)/J/(J-1); th=[gold(lambda x:limit(S,n,z/(1-z),x,U)) for z in(.1,.3,.6)]; t=3/7; b=limit(S,n,t,th[1],U)
            print("J=%3d T=%2d %8s (%.2f, sq %.2f) |"%(J,n+1,kind,off,q)," ".join("%.2f"%x for x in th),"| %.2f |"%app(off,n)," ".join("%6.2f"%(limit(S,n,t,x,U)/b) for x in(app(off,n),.5,0.)))
    print("more periods at fixed J: n(1 - best theta), J=10, equal .3 and signed, z=.3:")
    for kind in("equal","signed"): S=world(kind,10); U=contr(10); print(kind," ".join("%d:%.1f"%(n,n*(1-gold(lambda x:limit(S,n,3/7,x,U)))) for n in(50,200,800,3200)))

GRID=np.array([0,.1,.2,.3,.4,.5,.6,.7,.8,.9,1.])
def cv(X,t,U,raw=0):                                               # leave one period out: unbiased (normal data) for the excess of a table with n-1 degrees of freedom
    T,J=X.shape; tot=X.sum(0); SS=X.T@X; out=np.zeros(len(GRID)); tI=t*np.eye(J)
    m=(tot-X)/(T-1); x=(X-m)*sqrt((T-1)/T)/sqrt(T)             # variance of x = that of a cohort mean
    S=(SS[None]-X[:,:,None]*X[:,None,:]-(T-1)*m[:,:,None]*m[:,None,:])/(T-2)/T
    xu=x@U
    for i,th in enumerate(GRID):
        G=np.linalg.inv(U.T@(damp(S,th)+tI)@U+1e-9*np.eye(J-1)); g=np.einsum('rij,rj->ri',G,xu)
        out[i]=((g*g).sum(1)+t*(G*G).sum((1,2))-2*np.trace(G,axis1=1,axis2=2)).mean()
    return out if raw else GRID[np.argmin(out)]
def rules(kind):
    print("noise:",kind,"| volumes 1:10, normal, t estimated (volume weights, truncated) | rate = volume average + t*P*y | mean MSE / MSE of the best rule")
    print(" J   T    z | average | theta 1 | 1/2 | 0 | app's rule | leave-one-period-out | best fixed theta (value) | mean theta: app, l-o-p-o")
    for J in(6,10,30):
        v=np.geomspace(1,10,J); sd=v**-.5; sd/=sqrt((sd**2).mean()); C=world(kind,J); Sig=C*np.outer(sd,sd); L=np.linalg.cholesky(Sig); U=contr(J); w=v/v.sum(); I=np.eye(J); own=np.trace(Sig@(I-1/J))/(J-1)
        for T in(5,10,20,60):
            R={6:400,10:400,30:80}[J]
            for z in(.1,.3,.6):
                t2=z/(1-z)*own; K=Sig+t2*I; Ki=np.linalg.inv(K); v0=1/Ki.sum(); bst=np.mean(t2-t2*t2*np.diag(Ki)+v0*(1-t2*Ki.sum(1))**2)
                av=np.trace(np.outer(np.ones(J),w)@K@np.outer(w,np.ones(J)))/J-2*t2/J+t2; e=np.zeros((R,len(GRID)+2)); ta=[]; tc=[]
                for r in range(R):
                    X=rng.standard_normal((T,J))@L.T*sqrt(T); y=X.mean(0)+sqrt(t2)*rng.standard_normal(J); S=np.cov(X.T)/T
                    c=S@w; vw=w@c; t=max(0,(w@(y-w@y)**2-w@(np.diag(S)-2*c+vw))/(1-w@w)); q=np.sqrt(np.diag(S)); cr=((S/np.outer(q,q)).sum()-J)/J/(J-1)
                    a=min(app(cr,T-1),.999); b=cv(X,t,U) if t>0 else 0.; ta.append(a); tc.append(b)
                    if t>0:
                        M=np.stack([damp(S,x) for x in(*GRID,a,b)])+t*I+1e-9*I; Pq=PK(M,U)
                        lev=y-X.mean(0); base=w@y; f=base+t*(Pq@y); e[r]=((f-lev)**2).mean(1)-((base-lev)**2).mean()
                ex=e.mean(0); k=int(np.argmin(ex[:len(GRID)])); q=lambda x:"%6.2f"%((av+x)/bst)
                print("%2d %3d  %.1f |"%(J,T,z),q(0)," |".join(["",q(ex[10]),q(ex[5]),q(ex[0]),q(ex[-2]),q(ex[-1]),q(ex[k])+" (%.1f)"%GRID[k]]),"| %.2f %.2f"%(np.mean(ta),np.mean(tc)),flush=True)
{"check":check,"loo":loo,"summary":summary,"border":border,"best":best,"rules0":lambda:rules("independent"),"rules3":lambda:rules("equal"),"rulesf":lambda:rules("factor"),"ruless":lambda:rules("signed")}[sys.argv[1]]()
