# Independent check of the hand proofs in notes/worth-any-k.md (Theorems A and C). Separate code from worth-limit.py.
# Exact identities and inequalities in random worlds; Theorem C by numerical integration; numpy only, about 20 s.
import numpy as np, math
rng=np.random.default_rng(20261222)
def msqrt(M): w,U=np.linalg.eigh(M); return (U*np.sqrt(w))@U.T
worst=dict(identity=0,PSP=0,cov=0,contrast=0,deriv=0,x=0,ratio=0,sd=0)
for r in range(400):
    J=int(rng.integers(3,25)); F=rng.standard_normal((J,int(rng.integers(1,J+1))))*rng.uniform(0,2)
    S=np.diag(np.exp(rng.uniform(-2,3,J)))+F@F.T; o=np.ones(J)
    def Pt(t): Ki=np.linalg.inv(S+t*np.eye(J)); a=Ki@o; return Ki-np.outer(a,a)/(o@a)
    P=Pt(0); t2=math.exp(rng.uniform(-5,2)); t=math.exp(rng.uniform(-5,2)); K=S+t2*np.eye(J); I=np.eye(J)
    def blup(t):                                  # definition: GLS mean plus t K^-1 (y - mean), as a matrix acting on y
        Ki=np.linalg.inv(S+t*I); m=np.outer(o,Ki@o)/(o@Ki@o); return m+t*Ki@(I-m)
    g=lambda t:S@P@P@np.linalg.inv(I+t*P)
    n=lambda A,B:abs(A-B).max()/(1+abs(B).max())
    worst['identity']=max(worst['identity'],n(blup(t)-blup(0),t*g(t)))
    worst['PSP']=max(worst['PSP'],n(P@S@P,P))
    worst['cov']=max(worst['cov'],n(P@K@P,P+t2*P@P))
    # BLUP error uncorrelated with contrasts: Cov(f(t2)-theta, Cy)
    C=I-1/J; worst['contrast']=max(worst['contrast'],abs((blup(t2)@K-t2*I)@C).max()/abs(K).max())
    v=np.sqrt(np.diag(g(0)@K@g(0).T)); gp=-S@P@P@P@np.linalg.matrix_power(np.linalg.inv(I+t*P),2)
    p=np.linalg.eigvalsh(P)[-1]; worst['deriv']=max(worst['deriv'],(np.sqrt(np.diag(gp@K@gp.T))/(p*v)).max())
    A=P@P/np.trace(P@P); B=msqrt(K)@A@msqrt(K); s=math.sqrt(2)*np.linalg.norm(B); H=t2/s; kap=p*p/np.trace(P@P)
    x=s*p; worst['x']=max(worst['x'],x/(math.sqrt(2*kap)*(1+H*x)))
    worst['ratio']=max(worst['ratio'],np.linalg.norm(B,2)/np.linalg.norm(B)/((1+H*x)*math.sqrt(kap)))
    worst['sd']=max(worst['sd'],s*s*np.trace(P@P)/2/(1+t2*p)**2,2/np.trace(P@P)/s/s)
print("400 random worlds. Errors (should be ~0):",{k:float("%.1e"%worst[k]) for k in("identity","PSP","cov","contrast")})
print("ratios (should be <= 1):",{k:round(float(worst[k]),4) for k in("deriv","x","ratio","sd")})
z=np.linspace(-12,12,480001); dz=z[1]-z[0]; w=np.exp(-z*z/2)/math.sqrt(2*math.pi)*dz
def risk(h,c): T=h+z; a=np.where(T>c,T,0); return float((w*(a-h)**2).sum())
def bis(f,a,b):
    for _ in range(45):
        m=(a+b)/2; a,b=(m,b) if f(m)>0 else (a,m)
    return (a+b)/2
print("threshold of the truncated fit",round(bis(lambda h:risk(h,0)-h*h,.1,3),4))
hs=np.linspace(0,8,401); R0=np.array([risk(h,0) for h in hs]); print("fit: increasing",bool((np.diff(R0)>-1e-9).all()),"range",round(R0[0],3),round(R0[-1],3),"| fit - average decreasing",bool((np.diff(R0-hs**2)<1e-9).all()))
print("cut-off c | better than always fit for h < | sign changes | largest price | largest loss against the better of fit and average")
for c in(.84,1.12,1.2816,1.6449,2.48):
    R=np.array([risk(h,c) for h in hs]); d=R-R0; ch=int((np.diff(np.sign(np.where(abs(d)<1e-6,1e-6,d)))!=0).sum())
    print(c,"|",round(bis(lambda h:risk(h,0)-risk(h,c),0,c/2),3),"|",ch,"|",round(R.max(),2),"|",round((R-np.minimum(R0,hs**2)).max(),2))
# Added 2026-12-22 (review of article 2, Appendix A): an estimated scale, sigma^2^ = al sigma^2, and the units at tau^2 = 0.
w2=dict.fromkeys(("scaled step","v0"),0.); r2=dict.fromkeys(("s^/s, Q = P^2","s^/s, Q = P","scale part of s|P|"),0.); rg=np.random.default_rng(2205)
for _ in range(400):
    J=int(rg.integers(3,25)); L=rg.standard_normal((J,J+2))*np.exp(rg.normal(0,.7,(J,1))); S=L@L.T/J; I=np.eye(J); o=np.ones(J)
    def cp(M): Mi=np.linalg.inv(M); a=Mi@o; return Mi-np.outer(a,a)/(o@a)
    P=cp(S); al=math.exp(rg.normal(0,.5)); t2,th=np.exp(rg.normal(-1,1.5,2)); K=S+t2*I; n=int(rg.integers(2,200)); p=np.linalg.eigvalsh(P)[-1]
    g=lambda t:S@P@P@np.linalg.inv(I+t*P); f=lambda M,t:I-M@cp(M+t*I)
    w2["scaled step"]=max(w2["scaled step"],abs(f(al*S,th)-f(al*S,0)-th*g(th/al)/al).max()/abs(f(al*S,th)).max())
    w2["v0"]=max(w2["v0"],abs(np.diag(S@P@P@S@P@P@S)-np.diag(S@P@P@P@S)).max()/abs(np.diag(S@P@P@P@S)).max())
    for nm,Q in (("s^/s, Q = P^2",P@P/np.trace(P@P)),("s^/s, Q = P",P/np.trace(P))):
        sd=lambda M,a:math.sqrt(2*np.trace(Q@M@Q@M)+2/n*(a*np.trace(Q@S))**2)
        r2[nm]=max(r2[nm],abs(sd(al*S+th*I,al)/sd(K,1)-1)/(abs(al-1)+abs(th-t2)*p))
    r2["scale part of s|P|"]=max(r2["scale part of s|P|"],(p*np.trace(P)/np.trace(P@P))**2/((J-1)*p*p/np.trace(P@P)))
print("estimated scale, 400 random worlds. Errors (should be ~0):",{k:float("%.1e"%v) for k,v in w2.items()},"| ratios (should be <= 1):",{k:round(float(v),4) for k,v in r2.items()})
