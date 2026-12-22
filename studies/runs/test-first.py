# S206. Test for heterogeneity first, or always fit? Balanced portfolio, normal data, any J (article 2, Section 5).
# Case (I) of the article: S^2 ~ s chi2_{J-1}/(J-1), D ~ v chi2_n/n, n = J(T-1); factor 1 - D/S^2 truncated at 0.
# "Test first": use the factor only if the F ratio S^2/D exceeds its upper alpha point, else the portfolio average.
# Quadrature over the F ratio in closed conditional form (no simulation). Run: python3 studies/runs/test-first.py  (seconds)
import numpy as np, math
from math import lgamma
T=5
def dens(J):                                   # B = X/(X+Y), X chi2_{J-1}, Y chi2_n: Beta; X+Y independent of B
    a,b=(J-1)/2,J*(T-1)/2; x=(np.arange(400000)+.5)/400000
    lp=(a-1)*np.log(x)+(b-1)*np.log1p(-x)+lgamma(a+b)-lgamma(a)-lgamma(b); w=np.exp(lp)/400000
    return x,w/w.sum(),2*(a+b)                # E[X+Y] = 2(a+b)
def table(J):
    n=J*(T-1); x,w,m=dens(J); f=(x/(J-1))/((1-x)/n)      # F ratio when tau2 = 0
    cdf=np.cumsum(w); crit={al:f[np.searchsorted(cdf,1-al)] for al in(.2,.05)}
    def ex(z,al):                              # excess error in units of tau^2: (J-1)/J E[(q-z)^2 S^2]/tau^2
        F=f/(1-z)                              # S^2/D with s/v = 1/(1-z)
        q=np.maximum(1-1/F,0)
        if al: q=np.where(F>crit[al],q,0)
        if al is None: q=0*F
        S2=x*m/(J-1)                           # E[S^2 | B] in units of s; tau^2 = z s
        return (J-1)/J*float((w*(q-z)**2*S2).sum())/z
    return ex,crit
base=lambda z,J:(1-z)*(1+(1-z)/(J*z))          # error with known parameters, mean estimated, units of tau^2
print("error in units of tau^2, T = 5")
print("J  z | known | average | always fit | test 20% | test 5%")
for J in(6,10,30):
    ex,crit=table(J)
    for z in(.1,.2,.3,.5,.7):
        b=base(z,J); print(f"{J:2d} {z} | {b:.5f} | "+" | ".join(f"{b+ex(z,a):.5f}" for a in(None,0,.2,.05)))
def cross(g,lo=.005,hi=.95):
    for _ in range(40):
        m=(lo+hi)/2; lo,hi=(m,hi) if g(m)<0 else (lo,m)
    return lo
print("\nJ | average better than fit below z | test 20%, 5% better than fit below z | largest extra error of the 5% test over always fit, at z | same, 20% | largest saving of the 5% test, at z")
Z=np.arange(.01,.96,.01)
for J in(6,10,30,100):
    ex,_=table(J); e={a:np.array([ex(z,a) for z in Z]) for a in(None,0,.2,.05)}; b=np.array([base(z,J) for z in Z])
    r=[cross(lambda z:ex(z,a)-ex(z,0)) for a in(None,.2,.05)]; sg=[int((np.diff(np.sign(e[a]-e[0]))!=0).sum()) for a in(None,.2,.05)]
    rel=lambda a:(e[a]-e[0])/(b+e[0])*100
    p=lambda a:(rel(a).max(),Z[rel(a).argmax()])
    print(f"{J:3d} | {r[0]:.2f} | {r[1]:.2f}, {r[2]:.2f} (crossings {sg}) | +{p(.05)[0]:.1f}% at {p(.05)[1]:.2f} | +{p(.2)[0]:.1f}% at {p(.2)[1]:.2f} | {rel(.05).min():.1f}% at {Z[rel(.05).argmin()]:.2f}")
