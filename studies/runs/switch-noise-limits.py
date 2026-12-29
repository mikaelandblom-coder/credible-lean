"""EXPLORATION, post hoc to S266 and S267 (2026-12-29); no protocol. Two scratch runs kept so that the numbers in notes/switch-estimated-noise.md can be repeated.
A: own variance per cohort, tau^2 known: smallest credibility factor above which the fit beats the average. B: pulled variances, tau^2 by eq. (39), total kept: beta/alpha and the limit of
price/gain at h = 1 by formula, for the worlds of S267 and for very uneven true variances (looking for beta/alpha > 1). One draw of 10^6 cohorts each; seeds 1 and 5.
"""
import numpy as np
r=np.random.default_rng(1); N=1000000
for sk in (0,2.8):
  for T in (3,5,9,10,20):
    a=4/sk**2 if sk else 0
    z=r.standard_normal((N,T)) if not sk else (r.standard_gamma(a,(N,T))-a)/np.sqrt(a)
    e=z.mean(1)*np.sqrt(T); v=((z*z).sum(1)-e*e)/(T-1)
    def f(q,own):
      t=q/(1-q); k=t/(t+v); L2=t
      b=0
      if own: b=(k*e).mean()/k.mean()      # own average's fixed error (weights 1/(t+v))
      # rate-level = b + k(L+e-b) - L
      m=((k-1)**2).mean()*t+((b*(1-k)+k*e)**2).mean()
      return m-t
    out=[]
    for own in (0,1):
      lo,hi=1e-4,.95
      for _ in range(22):
        c=(lo+hi)/2
        if f(c,own)>0: lo=c
        else: hi=c
      out.append(round(c,3))
    print(sk,T,'border z: own factors, volume average',out[0],'| own average',out[1])
print("B")
import os
import importlib.util, numpy as np
sp=importlib.util.spec_from_file_location('p',os.path.join(os.path.dirname(os.path.abspath(__file__)),'switch-pulled-noise.py')); p=importlib.util.module_from_spec(sp); sp.loader.exec_module(p)
r=np.random.default_rng(5); n=1000000
def go(lab,e,own,sg,T):
    Z,c=p.weight(own,T); f=1/(Z*own+(1-Z)*c); b=(e*f).mean()/f.mean(); al=f.mean(); be=(f*f*(e-b)**2).mean(); h=1.; m1=h*p.Phi(h)+p.ph(h); m2=(1+h*h)*p.Phi(h)+h*p.ph(h)
    print(f"{lab}: Z {Z[0]:.2f} beta/alpha {be/al:.2f} limit h=1 kept eq39 {1+(be*m2-2*al*h*m1)/(h*h*(1/sg).mean()):.2f}")
for T in (5,10):
    for sk in (0,1.,2.8):
        for d in (False,True):
            e,own,sg=p.stats(r,(n,),T,sk,d); go(f"T={T} sk={sk} differ={d}",e,own,sg,T)
print('normal claims, true variances lognormal (log sd), or a few very noisy cohorts')
for T in (2,3,5,10):
    for ls in (.3,.6,1.,1.5):
        sg=np.exp(ls*r.standard_normal(n)-ls*ls/2); e=r.standard_normal(n)*np.sqrt(sg); own=sg*r.chisquare(T-1,n)/(T-1); go(f"T={T} log sd {ls}",e,own,sg,T)
    sg=np.where(r.random(n)<.5,.02,1.98); e=r.standard_normal(n)*np.sqrt(sg); own=sg*r.chisquare(T-1,n)/(T-1); go(f"T={T} .02/1.98",e,own,sg,T)
