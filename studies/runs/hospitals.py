# S204. Test for heterogeneity first, or always fit? The 23 hospitals of Datta, Hall and Mandal (2011), Table 3 (Morris and Christiansen 1995).
# The data are not in the repo: type columns x_i, D_i, MSE^S_i, MSE^PR_i of that table into a csv (23 rows, no header).
# Noise variances D_i as known, cubic in x_i, normal data; their unbiased estimator of tau2, truncated at 0; their test at 20%.
# Run: python3 studies/runs/hospitals.py <csv>   (about 5 s)
import sys, numpy as np, math
x,D,S,PR=np.loadtxt(sys.argv[1],delimiter=",").T
rng=np.random.default_rng(5)
k=23;X=np.vander(x,4,increasing=True);X=np.linalg.qr(X)[0]
V=np.einsum('ij,jk,ik->i',X,np.linalg.inv(X.T@(X/D[:,None])),X); print("MSE_S reproduced, max diff",abs(V-S).max(),"median increase %",np.median(100*(PR-S)/S))
M=np.eye(k)-X@X.T
def blup(y,t):
    w=1/(D+t[:,None]); G=np.einsum('ni,ij,ik->njk',w,X,X); b=np.linalg.solve(G,((w*y)@X)[:,:,None])[:,:,0]; f=b@X.T
    return f+(t[:,None]*w)*(y-f)
N=200000; crit=23.90 # chi2_19 upper 20 pct checked below
q=(rng.chisquare(19,2000000)>crit).mean(); print("size of test",q)
Pi=np.diag(1/D)-(X/D[:,None])@np.linalg.solve(X.T@(X/D[:,None]),(X/D[:,None]).T)
print("tau2 | mean MSE over hospitals: synthetic, always fit (truncated), test at 20% then drop | P(not rejected)")
for t in(0,.005,.01,.0177,.03,.06):
    u=rng.standard_normal((N,k))*math.sqrt(t); y=u+rng.standard_normal((N,k))*np.sqrt(D)
    th=np.maximum(((y@M)**2).sum(1)-(D*np.diag(M)).sum(),0)/(k-4)
    f=blup(y,th); s=blup(y,np.zeros(N)); rej=((y@Pi)*y).sum(1)>crit
    pt=np.where(rej[:,None],f,s); m=lambda a:((a-u)**2).mean()
    print(t,"| %.4f %.4f %.4f | %.2f"%(m(s),m(f),m(pt),1-rej.mean()))
