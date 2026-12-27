#!/usr/bin/env python3
# Outside-reader recomputation of article 3's CAS figures (paper/journal/a3/article.tex, Section 5 and Appendix A).
# A reproduction, not a comparison study. Written from the article's text and the public file alone, except where the
# text was not enough (studies/LOG.md, S251): ties at the size cuts, the tau^2 of the one-noise-level rules, the
# later-accident-years block and the pattern covariance G were then settled from article3-*.js / ultimates-persist.js.
# Needs numpy. Run:
#   curl -o wkcomp_pos.csv https://www.casact.org/sites/default/files/2021-04/wkcomp_pos.csv
#   python3 studies/runs/article3-outside.py wkcomp_pos.csv   (no argument: the repo's extract of that file; same output)
import csv, math, sys
from itertools import combinations
import numpy as np
if len(sys.argv)>1: rows=list(csv.DictReader(open(sys.argv[1])))
else:  # the repo's extract of the same file (studies/data/cas-wkcomp-lags.csv), under the public file's column names
    import os
    lines=[l for l in open(os.path.join(os.path.dirname(__file__),'../data/cas-wkcomp-lags.csv')) if not l.startswith('#')]
    names={'AY':'AccidentYear','LAG':'DevelopmentLag','PREM':'EarnedPremNet_D','PAID':'CumPaidLoss_D'}
    rows=[{names.get(k,k):v for k,v in r.items()} for r in csv.DictReader(lines)]
D={}
for r in rows:
    D[(r['GRCODE'],int(r['AccidentYear']),int(r['DevelopmentLag']))]=(float(r['CumPaidLoss_D']),float(r['EarnedPremNet_D']))
comps=sorted({k[0] for k in D},key=int)
def cell(c,y,a):
    if (c,y,a) not in D: return None
    paid,prem=D[(c,y,a)]
    if prem<100 or paid<0: return None
    return paid/prem, prem/1000
# cut 1997
f={}
for b in range(1,10):
    num=den=0
    for c in comps:
        for y in range(1988,1998):
            if y+b>1997: continue  # seen at lags b and b+1
            u=cell(c,y,b); v=cell(c,y,b+1)
            if u and v: num+=v[1]*v[0]; den+=u[1]*u[0]
    f[b]=num/den
p={10:1.0}
for a in range(9,0,-1): p[a]=p[a+1]/f[a]
kept={}
for c in comps:
    yrs=[]
    for y in range(1988,1998):
        a=1998-y
        u=cell(c,y,a)
        if u: yrs.append((y,a,u[0]/p[a],u[1],p[a]))
    if sum(1 for t in yrs if t[0]<=1992)>=3: kept[c]=yrs
C=list(kept); J=len(C)
def arr(i): return np.array([t[i] for c in C for t in kept[c]])
Y,A,U,W,P=[arr(i) for i in range(5)]
G=np.array([j for j,c in enumerate(C) for t in kept[c]])
def wm(v):
    vj=np.bincount(G,v,J); return vj, np.bincount(G,v*U,J)/vj
def fit_nu_tau(v):
    vj,m=wm(v); nu=np.sum(v*(U-m[G])**2)/(len(U)-J)
    return nu, tau_of(v,nu)
def tau_of(v,nu):
    vj,m=wm(v); V=vj.sum(); mb=np.sum(vj*m)/V
    return (np.sum(vj*(m-mb)**2)-(J-1)*nu)/(V-np.sum(vj**2)/V)
wbar=np.bincount(G,W,J)/np.bincount(G,None,J)
totw=np.bincount(G,W,J)
q=np.sort(wbar)
third=np.where(wbar<q[27],0,np.where(wbar<q[55],1,2))  # 27, 28, 28 companies
nu,tau2=fit_nu_tau(W*P); nuw,_=fit_nu_tau(W)
print('companies %d/%d, company-years %d, with accident year 1997: %d'%(len(comps),J,len(U),(Y==1997).sum()))
print('developed shares', ' '.join('%.4f'%p[a] for a in range(1,11)))
print('nu=%.4f tau2=%.4f thirds %s cuts %.4f %.4f'%(nu,tau2,np.bincount(third),q[27],q[55]))
Wbar=wbar[G]
def s2_of(model,par,w,pp,wb):
    if model==1: c,phi=par; return c+phi/(w*pp)
    if model==2: c,n0,k=par; return c+n0/(w**k*pp)
    if model==3: a,phi=par; return (a+phi/pp)/w
    if model==4: k,a,phi=par; return a/w**k+phi/(w*pp)
    if model==5: k,a,phi=par; return a*wb**(1-k)/w+phi/(w*pp)
def design(model,k):
    if model==1: return np.stack([np.ones(len(U)),1/(W*P)],1)
    if model==2: return np.stack([np.ones(len(U)),1/(W**k*P)],1)
    if model==3: return np.stack([1/W,1/(P*W)],1)
    if model==4: return np.stack([1/W**k,1/(W*P)],1)
    if model==5: return np.stack([Wbar**(1-k)/W,1/(W*P)],1)
v=W*P
vj,m=wm(v); al=v/vj[G]
y=v*(U-m[G])**2/(1-al)
keep=al<0.9
# E y is linear in the coefficients of s2
def Ey_design(X):
    out=X*(1-2*al)[:,None]
    for k in range(X.shape[1]):
        out[:,k]+=np.bincount(G,al**2*X[:,k],J)[G]
    return out*(v/(1-al))[:,None]
from itertools import combinations
def wls_nonneg(M,yy,wt):
    best=None
    n=M.shape[1]
    for r in range(n,0,-1):
        for S in combinations(range(n),r):
            S=list(S)
            A_=M[:,S]*np.sqrt(wt)[:,None]; b=yy*np.sqrt(wt)
            x=np.linalg.lstsq(A_,b,rcond=None)[0]
            if (x>=0).all():
                res=np.sum((A_@x-b)**2)
                if best is None or res<best[0]:
                    full=np.zeros(n); full[S]=x; best=(res,full)
    return best[1]
def irls(M,init=None,it=200):
    yy=y[keep]; Mk=M[keep]
    x=wls_nonneg(Mk,yy,np.ones(len(yy))) if init is None else init
    for i in range(it):
        mu=np.maximum(Mk@x,1e-12)
        x2=wls_nonneg(Mk,yy,1/mu**2)
        if np.allclose(x2,x,rtol=1e-10): x=x2; break
        x=x2
    return x,i
def dev(M,x):
    mu=np.maximum(M[keep]@x,1e-12); r=np.maximum(y[keep],1e-12)/mu
    return np.sum(2*(r-np.log(r)-1))
def fit(model):
    grid=[None] if model in(1,3) else [i*0.02 for i in range(76)]
    best=None
    for k in grid:
        M=Ey_design(design(model,k)); x,i=irls(M); d=dev(M,x)
        if best is None or d<best[0]: best=(d,k,x,i)
    return best
pars={}
for md in range(1,6):
    d,k,x,i=fit(md)
    if md==1: par=tuple(x)
    elif md==2: par=(x[0],x[1],k)
    elif md==3: par=tuple(x)
    else: par=(k,x[0],x[1])
    pars[md]=par
    print('year-effect model',md,[round(float(z),4) for z in par])

# ---- prices (every rule is given the tau^2 of the model taken as true)
one=np.ones(len(U))
def company_err(pi,lam,s2,tau2,use):
    sp=np.bincount(G,pi*use,J)
    E=np.bincount(G,(pi*use)**2*s2,J)/sp**2
    K=tau2+lam/sp
    inv=1/K; b=inv/inv.sum()
    z=(1-b)*tau2/(K-1/inv.sum())
    Cm=(1-z)[:,None]*b[None,:]+np.diag(z)
    err=tau2*np.sum((Cm-np.eye(J))**2,1)+(Cm**2)@E
    return err
groups={'all':np.ones(J,bool),'small':third==0,'mid':third==1,'large':third==2}
def agg(e,g): return np.sum(totw[g]*e[g])/totw[g].sum()
def price(e,best,g): return 100*(agg(e,g)/agg(best,g)-1)
one=np.ones(len(U))
def analyse(name,s2,tau,s2m):
    best=company_err(1/s2,1.0,s2,tau,one)
    o={'drop%d'%m_:company_err(1/s2,1.0,s2,tau,(Y<=1997-m_)*1.0) for m_ in (1,2,3,5)}
    o['mature']=company_err(W,nu,s2,tau,one) if s2m is None else company_err(1/s2m,1.0,s2,tau,one)
    o['w, one level']=company_err(W,nuw,s2,tau,one)
    o['wp, one level']=company_err(W*P,nu,s2,tau,one)
    drop=company_err(W*P,nu,s2,tau,(Y<=1996)*1.0)
    sp=np.bincount(G,W*P,J); E=np.bincount(G,(W*P)**2*s2,J)/sp**2
    K=tau+E; inv=1/K; b=inv/inv.sum(); z=(1-b)*tau/(K-1/inv.sum()); Cm=(1-z)[:,None]*b[None,:]+np.diag(z)
    o['wp, best factor']=tau*np.sum((Cm-np.eye(J))**2,1)+(Cm**2)@E
    print('--- prices in %% of the best error: %s (tau2=%.6f)'%(name,tau))
    for k,e in o.items(): print('  %-16s'%k,'  '.join('%s %.2f'%(g,price(e,best,m)) for g,m in groups.items()))
    print('  %-16s'%'wp: drop latest','  '.join('%s %.2f'%(g,100*(agg(drop,m)/agg(o['wp, one level'],m)-1)) for g,m in groups.items()))
analyse('no year effect',nu/(W*P),tau2,None)
for md in range(1,6):
    s2=s2_of(md,pars[md],W,P,Wbar); s2m=s2_of(md,pars[md],W,np.ones_like(P),Wbar)
    analyse('year-effect model %d'%md,s2,tau_of(1/s2,1.0),s2m)

# ---- noise diagnostics and the completed triangle (bootstrap: seed 1)
q1,q2=np.sort(wbar)[27],np.sort(wbar)[55]
th=third
lag=A; v=W*P
def yy(nu_):  # rescaled squared residual
    vj,m=wm(v); return v*(U-m[G])**2/(1-v/vj[G])
Yr=yy(0)
print('nu all',fit_nu_tau(v)[0],'mean y all',Yr.mean(),'lag1 mean',Yr[lag==1].mean(),(lag==1).sum(),sorted(set(lag)))
rng=np.random.default_rng(1)
rowsby=[np.where(G==j)[0] for j in range(J)]
def boot(comps_,fun,B):
    out=[]
    for b in range(B):
        s=rng.choice(comps_,len(comps_))
        idx=np.concatenate([rowsby[j] for j in s]); out.append(fun(idx))
    return np.percentile(out,[2.5,97.5])
lo_hi=boot(np.arange(J),lambda i:Yr[i][lag[i]==1].mean(),2000)
print('lag1 CI',lo_hi)
late=(lag>=7)&(lag<=10)
for k in range(3):
    cs=np.where(th==k)[0]
    f_=lambda i:Yr[i][lag[i]==1].mean()/Yr[i][late[i]].mean()
    allidx=np.concatenate([rowsby[j] for j in cs])
    print('third',k,'ratio',f_(allidx),boot(cs,f_,2000))
    med=np.median(wbar[cs])
    wts=[]
    for md in range(1,6):
        s=lambda p_:s2_of(md,pars[md],med,p_,med)
        wts.append(s(1.0)/s(p[1]))
    print('   median premium',med,'latest-year relative weight',np.round(wts,3))
# thirds of cells by premium
o=np.argsort(W,kind='stable'); n=len(W)
for k in range(3):
    idx=o[k*n//3:(k+1)*n//3]; print('cell third',k,Yr[idx].mean())
# completed triangle
p1=p[1]
recs=[]  # company, year, lag, U, w
info={}
for j,c in enumerate(C):
    for t in kept[c]:
        y=t[0]
        R={a:cell(c,y,a) for a in range(1,11)}
        info[(j,y)]=R
def completed(mode_common=False, need_all=True):
    out=[]
    for (j,y),R in info.items():
        others=[info[(jj,yy_)][10] for (jj,yy_) in info if jj==j and yy_!=y and info[(jj,yy_)][10]]
        if len(others)<2: continue
        m=sum(o_[0]*o_[1] for o_ in others)/sum(o_[1] for o_ in others)
        out.append((j,y,m,R))
    return out
def all_years():
    out=[]
    for j,c in enumerate(C):
        rec={}
        for y in range(1988,1998):
            R={a:cell(c,y,a) for a in range(1,11)}
            rec[y]=R
        ys=[y for y in rec if rec[y][10]]
        for y in range(1988,1998):
            others=[rec[yy_][10] for yy_ in ys if yy_!=y]
            if len(others)<2: continue
            m=sum(o_[0]*o_[1] for o_ in others)/sum(o_[1] for o_ in others)
            out.append((j,y,m,rec[y]))
    return out
def analyse(recs,label):
    tab={a:[] for a in (1,10)}
    for a in (1,10):
        rr=[(j,y,m,R[a][0]/p[a],R[a][1]) for j,y,m,R in recs if R[a]]
        tab[a]=rr
    J_=np.arange(J)
    def rel(comps_,cs_weights,common):
        vals=[]
        for a in (1,10):
            rr=tab[a]
            jj=np.array([r[0] for r in rr]); yr=np.array([r[1] for r in rr])
            dev=np.array([r[3]-r[2] for r in rr]); w=np.array([r[4] for r in rr])
            if common:
                for y in set(yr):
                    s=yr==y; dev[s]=dev[s]-np.sum(w[s]*dev[s])/w[s].sum()
            term=w*p[a]*dev**2
            num=np.bincount(jj,term,J); cnt=np.bincount(jj,None,J)
            vals.append((num,cnt))
        return vals
    for common in (False,True):
        vals=rel(None,None,common)
        for k in range(3):
            cs=np.where(th==k)[0]
            def stat(s):
                Y1=vals[0][0][s].sum()/vals[0][1][s].sum(); Y10=vals[1][0][s].sum()/vals[1][1][s].sum()
                return p1*Y10/Y1
            bs=[stat(rng.choice(cs,len(cs))) for b in range(2000)]
            print(label,'common removed' if common else 'as is','third',k,'weight %.3f'%stat(cs),np.round(np.percentile(bs,[2.5,97.5]),3))
    # slope
    for k in range(3):
        rr=[(R[1][0]/p[1]-m, R[10][0]-m, R[1][1]) for j,y,m,R in recs if R[1] and R[10] and th[j]==k]
        x=np.array([r[1] for r in rr]); z=np.array([r[0] for r in rr]); w=np.array([r[2] for r in rr])
        mx=np.sum(w*x)/w.sum(); mz=np.sum(w*z)/w.sum()
        print(label,'third',k,'slope with intercept %.3f through origin %.3f n %d'%(np.sum(w*(x-mx)*(z-mz))/np.sum(w*(x-mx)**2), np.sum(w*x*z)/np.sum(w*x*x),len(rr)))
analyse(all_years(),'all ten years')
for k in range(3):
    rr=[(y,R[10][0]-m,R[10][1]) for j,y,m,R in all_years() if R[10] and third[j]==k]
    yr=np.array([r[0] for r in rr]); d0=np.array([r[1] for r in rr]); ww=np.array([r[2] for r in rr])
    allr=[(y,R[10][0]-m,R[10][1]) for j,y,m,R in all_years() if R[10]]
    mean={y:sum(d*w for yy_,d,w in allr if yy_==y)/sum(w for yy_,d,w in allr if yy_==y) for y in set(yr)}
    d1=np.array([d-mean[y] for y,d,w in rr])
    print('third',k,'share of lag-10 mean square common to all companies %.2f'%(1-np.sum(ww*d1**2)/np.sum(ww*d0**2)))

# ---- later accident years
res=[]; 
ok=[]
for c in comps:
    good=all(D.get((c,y,1),(0,0))[1]>0 for y in range(1988,1998)) if True else False
    ok.append(good)
def keep_company(c):
    # premium positive all ten years; paid positive in all used cells and targets of the four cuts
    for y in range(1988,1998):
        if (c,y,1) not in D or D[(c,y,1)][1]<=0: return False
    for cc in (6,7,8,9):
        for y in range(1988,1988+cc):
            for lg in range(1,min(6,1987+cc-y+1)+1):
                if D[(c,y,lg)][0]<=0: return False
        if D[(c,1988+cc,6)][0]<=0: return False
    return True
S=[c for c in comps if keep_company(c)]
print('later years: companies',len(S))
def run(unit,rounds,own=False):
    acc={'wp':[], 'mat':[], 'matonly':[]}; wts=[]
    for cc in (6,7,8,9):
        T=1987+cc; pp={6:1.0}; n=len(S)
        for a in range(5,0,-1):
            yrs=[y for y in range(1988,T+1) if T-y+1>=a+1]
            pp[a]=pp[a+1]/(sum(D[(c,y,a+1)][0] for c in S for y in yrs)/sum(D[(c,y,a)][0] for c in S for y in yrs))
        U=np.array([D[(c,y,min(T-y+1,6))][0]/D[(c,y,1)][1]/pp[min(T-y+1,6)] for c in S for y in range(1988,T+1)])
        w=np.array([D[(c,y,1)][1]/unit for c in S for y in range(1988,T+1)])
        p_=np.array([pp[min(T-y+1,6)] for c in S for y in range(1988,T+1)]); g=np.repeat(np.arange(n),cc)
        x=1/(w*p_); n2,q2=0.0,1.0
        for it in range(rounds):
            v=n2+q2*x; Aj=np.bincount(g,1/v,n); Ub=np.bincount(g,U/v,n)/Aj
            yv=(U-Ub[g])**2+1/Aj[g]; om=1/v**2
            Sw,Sx,Sxx,Sy,Sxy=om.sum(),(om*x).sum(),(om*x*x).sum(),(om*yv).sum(),(om*x*yv).sum()
            det=Sw*Sxx-Sx*Sx; a_=(Sy*Sxx-Sx*Sxy)/det; b_=(Sw*Sxy-Sx*Sy)/det
            if a_<0: a_,b_=0,Sxy/Sxx
            if b_<0: b_,a_=0,Sy/Sw
            n2,q2=max(a_,0),max(b_,0)
        v=n2+q2*x; Aj=np.bincount(g,1/v,n); Ub=np.bincount(g,U/v,n)/Aj
        def tm(v,keep):
            a=keep/v; A_=np.bincount(g,a,n); h=A_>0
            Ub_=np.bincount(g,a*U,n)[h]/A_[h]; A_=A_[h]
            Q=np.sum(A_*(Ub_-np.sum(A_*Ub_)/A_.sum())**2); t=max(0,(Q-(len(A_)-1))/(A_.sum()-(A_**2).sum()/A_.sum()))
            om=1/(t+1/A_); return t, np.sum(om*Ub_)/om.sum()
        tgt=np.array([D[(c,T+1,6)][0]/D[(c,T+1,1)][1] for c in S]); prem=np.array([D[(c,T+1,1)][1] for c in S],float)
        one=np.ones_like(U)
        base=tm(v,one)
        for k,vv,keep in (('wp',v,one),('mat',n2+q2/w,one),('matonly',n2+q2/w,(p_>=0.99)*1.0)):
            t,m=tm(vv,keep) if own else base
            a=keep/vv
            r=m+t*np.bincount(g,a*(U-m),n)/(1+t*np.bincount(g,a,n))
            acc[k].append((r-tgt)**2)
        wts.append(prem/prem.sum()/4)
    wt=np.concatenate(wts); E={k:np.concatenate(acc[k]) for k in acc}
    tot={k:np.sum(wt*v) for k,v in E.items()}; d=E['mat']-E['wp']; Dm=np.sum(wt*d)
    se=2*math.sqrt(np.sum(wt**2*(d-Dm)**2))
    cl=math.sqrt(np.sum(np.sum((wt*(d-Dm)).reshape(4,-1),0)**2))
    print('unit',unit,'rounds',rounds,'own',own,' '.join('%s %.3f'%(k,1000*v) for k,v in tot.items()),'diff %.3f se %.3f clustered %.3f mature %.2f%% matonly %.1f%%'%(1000*Dm,1000*se,1000*cl,-100*Dm/tot['wp'],100*(tot['matonly']/tot['wp']-1)))
run(1,5); run(1,200); run(1,5,True)
run(1000,5)  # premium in $ millions instead: five rounds depend on the unit

# ---- pooled-pattern price
t2=tau2
Wk={}
for b in range(1,10):
    Wk[b]=sum(cell(c,y,b)[1] for c in comps for y in range(1988,1998) if y+b<=1997 and cell(c,y,b) and cell(c,y,b+1))
g={a:sum((1/p[k]-1/p[k+1])/Wk[k] for k in range(a,10)) for a in range(1,11)}
years=Y-1988
gv=np.array([g[10-t] for t in range(10)])
N=len(U); Dm=np.zeros((N,10)); Dm[np.arange(N),years]=1
K=t2*(G[:,None]==G[None,:])+np.diag(nu/(W*P))
for kind,fn in (('independent',np.minimum),('chain ladder',np.maximum)):
    Gm=nu*fn.outer(gv,gv); Kp=K+Dm@Gm@Dm.T
    def blup(M):
        l=t2*(G[:,None]==np.arange(J)[None,:])
        a=np.linalg.solve(M,l); b=np.linalg.solve(M,np.ones(N))
        return a+np.outer(b/b.sum(),1-a.sum(0))
    d=blup(K); dp=blup(Kp); l=t2*(G[:,None]==np.arange(J)[None,:])
    mse=lambda x:np.einsum('ik,ik->k',x,Kp@x)-2*np.einsum('ik,ik->k',x,l)+t2
    r=(mse(d)-mse(dp))/mse(dp)*100
    big=np.argsort(totw)[-3:]
    print(kind,'max %.3f median %.3f'%(r.max(),np.median(r)),'largest three',np.round(r[big],2),'rank of max',int((totw>totw[r.argmax()]).sum()))

# ---- Proposition on w against wp (no data beyond the developed shares)
pp_=[p[a] for a in range(1,11)][::-1]
def Hv(v): return sum(x*x for x in v)/sum(v)**2
def gap(g):
    w_=[(1+g)**t for t in range(10)]; return Hv([a*b for a,b in zip(w_,pp_)])-Hv(w_)
lo,hi=0.0,0.2
for i in range(60):
    m_=(lo+hi)/2
    lo,hi=(m_,hi) if gap(m_)>0 else (lo,m_)
print('H(wp)<=H(w) from premium growth %.4f; still negative at'%lo,all(gap(g)<0 for g in (0.08,0.5,1,5,10,100)))
from fractions import Fraction as F
def ex(Ws,A,phi,tau2,shares,k):
    def within(v,s):
        V=sum(v); mv=sum(a*a*b for a,b in zip(v,s))/V**2
        return (sum(a*b for a,b in zip(v,s))-V*mv)/(len(v)-1)
    out={}
    for name,r in (('w',[F(1),F(1)]),('wp',shares)):
        nu=sum(within([W*x for x in r],[A+phi/(W*q) for q in shares]) for W in Ws)/len(Ws)
        W=Ws[k]; v=[W*x for x in r]; s=[A+phi/(W*q) for q in shares]
        E=sum(a*a*b for a,b in zip(v,s))/sum(v)**2
        z=tau2/(tau2+nu/sum(v))
        out[name]=(nu,E,z,(1-z)**2*tau2+z*z*E)
    for n,(nu,E,z,err) in out.items(): print('  ',n,'nu',nu,'E',E,'z',z,'err',err,float(err))
sh=[F(1),F(1,4)]
print('small company A=3 tau2=4 premiums 1,10'); ex([F(1),F(10)],F(3),F(1),F(4),sh,0)
print('same, both premium 1'); ex([F(1),F(1)],F(3),F(1),F(4),sh,0)
print('one company A=2 tau2=1'); ex([F(1)],F(2),F(1),F(1),sh,0)
print('one company A=2 tau2=100'); ex([F(1)],F(2),F(1),F(100),sh,0)
