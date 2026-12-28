# S256, part A. Separate check of the by-hand rate formulas in notes/estimated-correlation-proofs.md (sections 1, 2), written by an agent that saw only the claims (labels A1-A3, B, F as in that list). Numerical check and search for counterexamples, no protocol. About 2 minutes.
"""Independent check of claims A1,A2,A3,B,F. Seeded. Claimed formulas appear only on the 'claim' side."""
import numpy as np, itertools, time
from scipy import stats, optimize, integrate
rng=np.random.default_rng(20261228); t0=time.time()
def head(s): print(f"\n== {s}",flush=True)
def randcorr(J,kind):
    if kind==0: L=rng.normal(size=(J,J+3)); R=L@L.T
    elif kind==1: l=rng.normal(size=J)*3; R=np.outer(l,l)+np.eye(J)          # one factor, mixed signs
    elif kind==2: L=rng.normal(size=(J,J)); L[:,-1]*=1e-4; R=L@L.T+1e-9*np.eye(J) # nearly singular
    else: e=rng.normal(size=(J,J)); R=np.eye(J)*J*4+(e+e.T)                 # weak
    s=np.sqrt(np.diag(R)); return R/np.outer(s,s)
def world(J,kind):
    tau2=10**rng.uniform(-2,2); w=10**rng.uniform(-3,3,size=J)
    if rng.random()<.3: w[0]*=1e6
    v=1/w; R=randcorr(J,kind); E=R*np.sqrt(np.outer(v,v)); np.fill_diagonal(E,0)
    return tau2,v,R,E
def mse(b,j,tau2,V):
    "exact error of m+b'(Y-m) for theta_j from the joint covariance of (theta, noise)"
    c=b.copy(); c[j]-=1; return tau2*c@c+b@V@b      # theta part + noise part
def pw_err(j,tau2,v,E,n):
    "exact change in error (vs no table), A2 rule, Ehat=Wishart(n,V)/n entries independent of Y (normal data)"
    J=len(v); a=tau2+v; V=np.diag(v)+E; z=tau2/a
    # E over Ehat of quadratic form, by covariance algebra: Cov(Vh_ji,Vh_jk)=(V_jj V_ik+V_jk V_ji)/n
    O=(V[j,j]*V+np.outer(V[j],V[j]))/n; O[j]=0; O[:,j]=0
    b=-z[j]*E[j]/a; b[j]=z[j]
    var=z[j]**2*np.sum(np.outer(1/a,1/a)*O*(V+tau2*np.eye(J)))
    return mse(b,j,tau2,V)+var-z[j]*v[j]

head("A1")
w1=w2=0;viol=0;ndef=0
for it in range(6000):
    J=rng.integers(2,15); tau2,v,R,E=world(J,it%4); V=np.diag(v)+E; a=tau2+v;z=tau2/a;j=rng.integers(J)
    b=np.zeros(J);b[j]=z[j]; e0=mse(b,j,tau2,V)
    # best linear via whitening, not the formula
    s=np.sqrt(a); K=(V+tau2*np.eye(J))/np.outer(s,s); y=np.linalg.solve(K,tau2*np.eye(J)[j]/s)/s
    gain=e0-mse(y,j,tau2,V); claim=z[j]**2*E[j]@np.linalg.solve(np.diag(a)+E,E[j])
    w1=max(w1,abs(e0/(z[j]*v[j])-1)); w2=max(w2,abs(gain-claim)/(z[j]*v[j]))
    ev=np.linalg.eigvalsh(R); S=np.sum((1-z)*R[j]**2)-(1-z[j]); g=claim/(z[j]*v[j])
    if g<z[j]*S/ev[-1]*(1-1e-7)-1e-12 or g>z[j]*S/max(ev[0],1e-15)*(1+1e-7)+1e-12: viol+=1
print("max rel err of z v:",w1," max |gain-claim|/(zv):",w2," bound violations:",viol,"of 6000")

head("A2 exact identity: Ehat on 6 random tables, enumerated")
w=0
for it in range(3000):
    J=rng.integers(2,10); tau2,v,R,E=world(J,it%4); V=np.diag(v)+E;a=tau2+v;z=tau2/a;j=rng.integers(J)
    p=rng.dirichlet(np.ones(6)); N=rng.standard_t(3,size=(6,J,J))*np.sqrt(np.outer(v,v)); N=N+N.transpose(0,2,1)
    N-=np.tensordot(p,N,1); H=E+N
    for k in range(6): np.fill_diagonal(H[k],0)
    err=0
    for k in range(6):
        b=-z[j]*H[k][j]/a; b[j]+=z[j]; err+=p[k]*mse(b,j,tau2,V)
    c=H[:,j]-E[j]; Om=(p[:,None]*c).T@c; Ai=np.diag(1/a)
    cl=z[j]**2*(np.trace((Ai+Ai@E@Ai)@Om)-E[j]@(Ai-Ai@E@Ai)@E[j])
    w=max(w,abs(err-z[j]*v[j]-cl)/(err+z[j]*v[j]))
print("max rel error",w)

head("A2 consequence (pairwise covariances, normal, border 1/(T-2)) vs exact")
def equi(J,r,z):
    v=np.ones(J); tau2=z/(1-z); E=r*(np.ones((J,J))-np.eye(J)); return tau2,v,E
print("common correlation r, z=.5: r^2(T-2) and change in error / no-table error (negative = table better)")
for J,T,r in [(3,20,.3),(5,10,.4),(10,10,.4),(10,20,.3),(50,10,.4),(50,50,.2),(200,50,.2),(200,1000,.05)]:
    d=pw_err(0,*equi(J,r,.5),T-1); d0=mse(np.r_[.5,np.full(J-1,-.5*r/2)],0,1.,(1-r)*np.eye(J)+r)-.5
    print(f" J={J:3d} T={T:4d} r={r}: claim ratio {r*r*(T-2):.2f}; exact {d/.5:+.3f}; with the TRUE table {d0/.5:+.3f}")
print("exact border r^2*(T-2) for common r (1 = claim), z=.5; nan = table never better for r in (0,1)")
for J in (3,5,10,30):
    o=[]
    for T in (5,10,20,50,200,2000):
        g=np.linspace(.001,.999,3000); d=np.array([pw_err(0,*equi(J,x,.5),T-1) for x in g]); k=np.where(d<0)[0]
        o.append((g[k[0]]**2*(T-2),g[k[-1]]) if len(k) else (np.nan,np.nan))
    print(f" J={J:2d}: "+"  ".join(f"{a:.2f}(up to r={b:.2f})" for a,b in o)+"   T=5,10,20,50,200,2000")
bad1=bad2=tot=0; b1=(0,);b2=(0,)
for it in range(20000):
    J=rng.integers(3,11);T=rng.integers(3,21);tau2,v,R,E=world(J,it%4);z=tau2/(tau2+v);j=rng.integers(J)
    v0=z[j]*v[j]; d=pw_err(j,tau2,v,E,T-1)/v0
    wt=1-z.copy();wt[j]=0; av=(wt*R[j]**2).sum()/wt.sum(); q=av*(T-2); tot+=1
    if q>1 and d>0: bad1+=1; b1=max(b1,(d,J,T,round(q,2)))
    if q<1 and d<0: bad2+=1; b2=min(b2,(d,J,T,round(q,2)))
print(f"random worlds {tot}: claim says table wins but loses {bad1} (worst {b1}); says loses but wins {bad2} (worst {b2})")
# is the neglected term really third order in E? E scaled by eps, J=6, T=6
J=6;T=6;R=randcorr(J,3);tau2=1.;v=np.ones(J)
for eps in (1e-1,1e-2,1e-3):
    E=(R-np.eye(J))*eps*4; d=pw_err(0,tau2,v,E,T-1); r2=E[0,1:]**2
    kept=.25*.5*((1+r2).sum()/(T-1)-r2.sum()); print(f" eps={eps}: (exact-kept)/|E|^2 = {(d-kept)/np.sum(E**2):.4f}, /|E|^3 = {(d-kept)/np.sum(E**2)**1.5:.2f}")

head("A2/A3 with Ehat from the SAME data (levels integrated out, noise simulated)")
def sim(J,T,z,noise,N,mode,k_true=None,r_true=None,reps=10):
    "returns (change/no-table error, se) for same-data and independent-copy Ehat; own noise so that Var(X)=T"
    tau2=z/(1-z); a=tau2+1; out=[]
    for _ in range(reps):
        X=noise(N,J,T);Z=noise(N,J,T);r=[]
        def Eh(X):
            C=X-X.mean(2,keepdims=True)
            if mode=='pair': H=np.einsum('nt,njt->nj',C[:,0],C)/(T-1)/T; H[:,0]=0
            else: # one coefficient: mean of all off-diagonal covariances (common pattern)
                s=C.sum(1);k=((s**2).sum(1)-(C**2).sum((1,2)))/(J*(J-1))/(T-1)/T; H=np.repeat(k[:,None],J,1);H[:,0]=0
            return H
        u=X.mean(2); base=(1-z)**2*tau2+z*z*u[:,0]**2
        kh=[]
        for H in (Eh(X),Eh(Z)):
            e=tau2*((1-z)**2+z*z*(H**2).sum(1)/a**2)+z*z*(u[:,0]-(H*u).sum(1)/a)**2
            r.append((e-base).mean()/z); kh.append(H[:,1])
        out.append(r+[np.concatenate(kh).mean(),np.concatenate(kh).var()])
    o=np.array(out); return o.mean(0),o.std(0,ddof=1)/np.sqrt(reps)
def shock(rho_r,law,own='n'):
    def f(N,J,T):
        if law=='n': f=rng.normal(size=(N,1,T))
        elif law=='sym': f=rng.choice([-1.,1.],size=(N,1,T))*(rng.random((N,1,T))<.02)/np.sqrt(.02)
        else: f=((rng.random((N,1,T))<law)-law)/np.sqrt(law*(1-law))
        g=rng.normal(size=(N,J,T)) if own=='n' else (rng.gamma(own,size=(N,J,T))-own)/np.sqrt(own)
        return np.sqrt(T)*(np.sqrt(rho_r)*f+np.sqrt(1-rho_r)*g)
    return f
print("  z=.5. columns: same-data change, independent-copy change (se), E khat, k^2/Var(khat) or r^2(T-2)")
for mode,J,T,r,law,own in [('pair',4,10,.4,'n','n'),('pair',4,10,.4,.02,'n'),('pair',4,10,.4,.02,.1),('pair',4,20,.4,.02,'n'),('pair',4,10,.4,'sym','n'),
      ('one',4,10,.4,'n','n'),('one',4,10,.4,.02,'n'),('one',4,20,.4,.05,'n'),('one',4,20,.3,.1,'n'),('one',4,10,.3,.2,'n'),('one',4,10,.3,.8,'n'),('one',4,10,.3,.98,'n'),('one',4,10,.2,'n',.1),('one',4,40,.3,.02,'n'),('one',4,80,.3,.02,'n'),('one',4,60,.1,.02,'n')]:
    m,s=sim(J,T,.5,shock(r,law,own),40000,mode)
    c=r*r*(T-2) if mode=='pair' else r*r/m[3]
    print(f" {mode:4s} J={J} T={T} r={r} p={law} own={own}: same {m[0]:+.4f} ({s[0]:.4f}) indep {m[1]:+.4f} ({s[1]:.4f})  Ekhat {m[2]:.3f}  ratio {c:.2f}")

head("A3: exact border, known-independent khat; one-step rule and full plug-in inverse")
def a3(J,r,z,cv):
    tau2,v,E=equi(J,r,z);V=np.eye(J)+E;a=tau2+1;n0=z
    q=(np.arange(4000)+.5)/4000; kh=stats.gamma.ppf(q,1/cv**2)*cv**2; kh*=1/kh.mean(); cv_eff=kh.std(); kh=kh*r
    one=full=0
    # coefficients: b_1 = x, others = y
    y=-z*kh/a; x=np.full_like(y,z)
    def er(x,y): return tau2*((x-1)**2+(J-1)*y**2)+(1-r)*(x**2+(J-1)*y**2)+r*(x+(J-1)*y)**2
    one=er(x,y).mean()/z-1
    d=a-kh; c=kh/(d*(d+J*kh)); full=er(tau2*(1/d-c),-tau2*c)[kh<a].mean()/z-1 if (kh<a*.999).all() else np.nan
    return cv_eff**2,one,full
for J,r,z in [(4,.05,.5),(10,.05,.5),(10,.2,.5),(50,.05,.5),(200,.05,.5),(1000,.01,.5),(200,.001,.5)]:
    print(f" J={J} r={r}: "+" | ".join("k^2/Var={:.2f}: one-step {:+.4f}, full {:+.4f}".format(1/x[0],x[1],x[2]) for x in [a3(J,r,z,c) for c in (.01,.5,.9,1.1,2.)]))
def mixed():
    # single coefficient, S of mixed sign with negative cubic term: wins although k^2<Var
    J=5;r=.2;tau2,v,E=equi(J,-r,.5);V=np.eye(J)+E;a=2.
    for cv2 in (1.0,1.2,1.4):
        e=0
        for s in (-1,1):
            b=-.5*E[0]*(1+s*np.sqrt(cv2))/a;b[0]=.5;e+=.5*mse(b,0,tau2,V)
        print(f" negative common corr -.2, J=5: k^2/Var={1/cv2:.2f} one-step {e/.5-1:+.4f}")
mixed()

head("B: E(BS)-E(BSy) by integration over SS and enumeration/moments of f")
def riskdiff(J,T,rho,tau2,second_BS,first_BS):
    "sigma2=1. U ~ N(0,a) on J-1 dims, posterior mean zU; vhat independent of SS"
    a=tau2+1/T;zb=1/T/a
    inv=integrate.quad(lambda x:stats.chi2.pdf(x,J-1)/x,0,np.inf,limit=200)[0]/a
    dfy=(J-1)*(T-1); m1y=1/T; m2y=(1+2/dfy)/T**2
    f=lambda m1,m2:-2*zb*(J-1)*m1+(J-1)**2*m2*inv
    return (f(first_BS,second_BS)-f(m1y,m2y))*a*T*T   # scaled
def mom_enum(J,T,x,p,rho):
    "exact moments of pooled vhat, f discrete values x probs p scaled to variance rho"
    m=p@x; x=(x-m)/np.sqrt(p@(x-m)**2)*np.sqrt(rho); df=J*(T-1);m1=m2=0
    for c in itertools.product(range(len(x)),repeat=T):
        q=np.prod(p[list(c)]); f=x[list(c)]; nc=J*((f-f.mean())**2).sum(); mu=df+nc
        m1+=q*mu; m2+=q*(mu*mu+2*(df+2*nc))
    return m1/df/T,m2/(df*T)**2
gh,gw=np.polynomial.hermite_e.hermegauss(8);gw=gw/gw.sum()  # exact for degree<=15: normal shock
bad=0;wb=0
for J in (4,5,8,30):
    for T in (2,3,4):
        f=lambda lr:riskdiff(J,T,np.exp(lr),.7,*mom_enum(J,T,gh,gw,np.exp(lr))[::-1])
        root=np.exp(optimize.brentq(f,-12,3)); A,Bq,C=(J-1)*(T+1),4*(T-1/J),-2/J
        cl=(-Bq+np.sqrt(Bq*Bq-4*A*C))/2/A; wb=max(wb,abs(root/cl-1))
print("normal shock: max rel diff between numerical and claimed border",wb)
for J in (4,5,8):
    for T in (2,3):
        r=1/(2*(J*T-1)); best=(9,)
        for s in range(6):
            def g(y):
                pr=np.exp(y[3:]-y[3:].max());pr/=pr.sum(); return riskdiff(J,T,r,.7,*mom_enum(J,T,y[:3],pr,r)[::-1])
            o=optimize.minimize(g,rng.normal(size=6),method='Nelder-Mead',options=dict(maxiter=700)); best=min(best,(o.fun,s))
        x2=np.array([-1.,1.]);p2=np.array([.5,.5]); h=lambda lr:riskdiff(J,T,np.exp(lr),.7,*mom_enum(J,T,x2,p2,np.exp(lr))[::-1])
        rt=np.exp(optimize.brentq(h,-12,3)); print(f" J={J} T={T}: min over 3-point laws at rho=1/(2(JT-1)): {best[0]:+.5f} (>0 BSy better); two-point +-1 border = {rt/r:.4f} x claimed bound")
print("direct simulation (common draws), incl. versions cut at zero: BS minus BSy, summed error, (se)")
def simB(J,T,rho,tau2,p,N=400000):
    f=((rng.random((N,1,T))<p)-p)/np.sqrt(p*(1-p)) if p else rng.normal(size=(N,1,T))
    th=np.sqrt(tau2)*rng.normal(size=(N,J)); X=th[:,:,None]+np.sqrt(rho)*f+rng.normal(size=(N,J,T))
    Y=X.mean(2);U=Y-Y.mean(1,keepdims=True);d=th-th.mean(1,keepdims=True);SS=(U**2).sum(1)
    W=X-Y[:,:,None]; vb=(W**2).sum((1,2))/(J*(T-1))/T; W=W-W.mean(1,keepdims=True); vy=(W**2).sum((1,2))/((J-1)*(T-1))/T
    r=[]
    for cut in (0,1):
        e=[]
        for v in (vb,vy):
            q=1-(J-1)*v/SS; q=np.maximum(q,0) if cut else q; e.append(((q[:,None]*U-d)**2).sum(1))
        x=e[0]-e[1]; r+=[x.mean(),x.std()/np.sqrt(N)]
    a=tau2+1/T
    f_=riskdiff(J,T,rho,tau2,*(mom_enum(J,T,np.array([0,1.]),np.array([1-p,p]),rho) if p else mom_enum(J,T,gh,gw,rho))[::-1])/(a*T*T)
    return r+[f_]
for J,T,rho,tau2,p in [(8,3,.5,.3,0),(8,3,.5,.3,.02),(8,5,.05,.1,0),(8,3,.005,.05,0),(8,3,.05,.02,0),(8,3,.05,1,0),(8,3,.2,.0,0),(8,3,.3,.02,.5),(8,3,.5,3.,0)]:
    r=simB(J,T,rho,tau2,p); print(f" J={J} T={T} rho={rho} tau2={tau2} p={p}: uncut {r[0]:+.5f} ({r[1]:.5f}) exact {r[4]:+.5f} | cut at 0 {r[2]:+.5f} ({r[3]:.5f})")

head("F")
def r2(a,b):
    a=a-a.mean(-1,keepdims=True);b=b-b.mean(-1,keepdims=True);return (a*b).sum(-1)**2/((a*a).sum(-1)*(b*b).sum(-1))
w=0
for T in (2,3,4,5,6):
    P=np.array(list(itertools.permutations(range(T))))
    for _ in range(200):
        a=rng.standard_cauchy(T)**3;b=rng.pareto(.3,T); w=max(w,abs(r2(a,b[P]).mean()*(T-1)-1))
print("enumeration over permutations, very heavy tails: max rel error",w)
for T in (3,10):
    a=rng.pareto(.5,(400000,T));b=np.exp(3*rng.normal(size=(400000,T)));q=r2(a,b);print(f" MC iid T={T}: {q.mean()*(T-1):.4f} ({q.std()/632.5*(T-1):.4f})")
    s=np.r_[10,np.ones(T-1)];q=r2(rng.normal(size=(400000,T))*s,rng.normal(size=(400000,T))*s);q1=r2(rng.normal(size=(400000,T))*s,rng.normal(size=(400000,T)))
    print(f"   OUTSIDE assumptions: one year 10x sd in both: E r^2*(T-1) = {q.mean()*(T-1):.2f}; in one cohort only: {q1.mean()*(T-1):.3f}")
head("A2: missing second-order term; B: version cut at zero, border search")
J=6;T=6;n=T-1
for eps in (1e-1,1e-2,1e-3):
    R=randcorr(J,0); v=rng.uniform(.2,3,J);tau2=1.;z=tau2/(tau2+v);E=eps*R*np.sqrt(np.outer(v,v));np.fill_diagonal(E,0)
    r=E/np.sqrt(np.outer(v,v));g=1-z;d=pw_err(0,tau2,v,E,n)/(z[0]**2*v[0])
    kept=(g[1:]*(1+r[0,1:]**2)).sum()/n-(g[1:]*r[0,1:]**2).sum(); extra=(np.outer(g,g)*r**2)[1:,1:].sum()/n
    print(f" eps={eps}: exact-kept {d-kept:.4e}; sum_(i!=k)(1-z_i)(1-z_k)r_ik^2/(T-1) = {extra:.4e}")
cnt=[0,0]
rng=np.random.default_rng(5)
for it in range(20000):
    J=rng.integers(3,11);T=rng.integers(3,21);tau2,v,R,E=world(J,it%4);z=tau2/(tau2+v);j=rng.integers(J)
    wt=1-z;wt[j]=0
    if (wt*R[j]**2).sum()/wt.sum()*(T-2)>1: cnt[0]+=1; cnt[1]+=pw_err(j,tau2,v,E,T-1)>0
print(" fresh random worlds where claim says the table wins:",cnt[0]," of these it loses:",cnt[1])
for tau2 in (.02,.1,.3,1.):
    print(f" cut at 0, J=8 T=3 tau2={tau2}, normal shock, BS-BSy (se): "+"  ".join("rho={}: {:+.4f} ({:.4f})".format(q,*simB(8,3,q,tau2,0,200000)[2:4]) for q in (.05,.1,.3,1.,3.)))
print(f"done {time.time()-t0:.0f}s")
