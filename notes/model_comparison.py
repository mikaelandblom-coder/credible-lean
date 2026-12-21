"""Check of notes/model-comparison.md section 5: pathwise bound, its expectation, and balanced rules (random worlds, skewed noise)."""
import numpy as np
g=np.random.default_rng(5)
viol=0;tot=0;rows=[];balviol=0
for w in range(1500):
    J=int(g.choice([5,20,80]));m=int(g.choice([2,5,20]));n=int(g.choice([1,3,8]))
    v=g.lognormal(0,1,J);v/=v.sum();q=np.sqrt(v)
    s2W=.02/J*g.choice([.3,1,3])         # s^2/W, noise var per card s2W/v_j
    c=float(g.choice([0,.01])); drift=float(g.choice([0,.1]))*(g.normal(size=J) if g.random()<.5 else np.ones(J))
    mu=1+.25*g.normal(size=J)
    P=mu+g.choice([.03,.15,.6],size=(m,1))*g.normal(size=(m,J)); P[:, :]+=g.choice([0,.1])*g.normal(size=(m,1))
    tgt=mu+drift
    L=((P-tgt)**2*v).sum(1);b=L.argmin();R=400
    D=((P-P[b])*q);D=np.delete(D,b,0);U,sv,Vt=np.linalg.svd(D,full_matrices=False);B=Vt[sv>1e-9*sv.max()];r=len(B)
    def noise(): return g.exponential(size=(R,J))-1
    eps=sum(np.sqrt(s2W/v)*noise()+np.sqrt(c)*(g.exponential(size=(R,1))-1) for _ in range(n))/n
    X=mu+eps
    S=((X**2*v).sum(1)[:,None]-2*(X*v)@P.T+(P**2*v).sum(1))
    k=S.argmin(1);Lh=L[k]
    N=np.linalg.norm(((X-tgt)*q)@B.T,axis=1)
    viol+=(np.sqrt(Lh)>np.sqrt(L[b])+2*N+1e-9).sum();tot+=R
    dr=np.linalg.norm(B@(drift*q));one=np.linalg.norm(B@q)
    EN2=r*s2W/n+c/n*one**2+dr**2
    thm=(np.sqrt(L[b])+2*np.sqrt(EN2))**2
    d=P-P[b];old=np.sqrt((4*(((d*v)**2)*(s2W/v)).sum(1)+4*c*((d*v).sum(1))**2).sum()/n)
    if (drift==0).all(): rows.append((Lh.mean()/thm,(thm-L[b])/L[b],old/L[b],(Lh.mean()-L[b])/L[b]))
    assert Lh.mean()<=thm*1.02+4*Lh.std()/20,(Lh.mean(),thm)
    # balanced: common shock + common drift leave choice unchanged
    Pb=P-(P@v)[:,None]+1
    f=lambda X:((X**2*v).sum(1)[:,None]-2*(X*v)@Pb.T+(Pb**2*v).sum(1)).argmin(1)
    balviol+=(f(X)!=f(X+g.normal(size=(R,1)))).sum()
print("path violations",viol,"of",tot,"; balanced choice changed by common shift",balviol)
a=np.array(rows);print("no drift: median E L/thm %.2f; excess allowed: new %.2f old %.2f actual %.3f"%tuple(np.median(a,0)));print("90%% new %.1f old %.1f actual %.2f"%tuple(np.quantile(a[:,1:],.9,axis=0)))
