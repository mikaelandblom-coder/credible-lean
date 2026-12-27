#!/usr/bin/env python3
# POST HOC additions to article3-outside.py (studies/LOG.md, S252), prompted by an AI review of article 3 after the
# reproduction (S251). Exploration, no protocol: (1) company-bootstrap intervals for the two headline prices of the fit
# without a year effect, and the premium share of the five largest companies; (2) on the later accident years, rules with
# one noise level beside the fitted year-part rule. Seed 252, 2000 resamples. Run: python3 studies/runs/article3-outside-post.py
import contextlib, io, math, os, sys
import numpy as np
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'article3-outside.py')).read()
env = {'__file__': os.path.join(os.path.dirname(os.path.abspath(__file__)), 'article3-outside.py')}
sys.argv = sys.argv[:1]
with contextlib.redirect_stdout(io.StringIO()):
    exec(src, env)
J, G, U, W, P, Y, nu, tau2, totw = (env[k] for k in ('J', 'G', 'U', 'W', 'P', 'Y', 'nu', 'tau2', 'totw'))

# (1) link ratios fixed; the companies are resampled, nu and tau2 refitted on each resample
ssq = np.array([np.sum((W * P * (U - np.average(U[G == j], weights=(W * P)[G == j])) ** 2)[G == j]) for j in range(J)])
vj = np.bincount(G, W * P, J); mj = np.bincount(G, W * P * U, J) / vj; nj = np.bincount(G, None, J)
shape = {}  # per company: believed total precision and noise of the weighted mean, both in units of nu
for k, v, use in (('best', W * P, np.ones(len(U))), ('drop latest', W * P, (Y <= 1996) * 1.0), ('as mature', W, np.ones(len(U)))):
    sp = np.bincount(G, v * use, J)
    shape[k] = (sp, np.bincount(G, (v * use) ** 2 / (W * P), J) / sp ** 2)
def prices(idx):
    n_u = ssq[idx].sum() / (nj[idx].sum() - len(idx))
    v, m = vj[idx], mj[idx]; V = v.sum(); mb = np.sum(v * m) / V
    t2 = max(1e-12, (np.sum(v * (m - mb) ** 2) - (len(idx) - 1) * n_u) / (V - np.sum(v ** 2) / V))
    e = {}
    for k, (sp, e1) in shape.items():
        # best and drop latest: precision v/nu, factor 1; as mature: precision w, factor nu
        K = t2 + n_u / sp[idx]; inv = 1 / K; bb = inv / inv.sum(); z = (1 - bb) * t2 / (K - 1 / inv.sum())
        C = (1 - z)[:, None] * bb[None, :]; C[np.diag_indices(len(z))] += z - 1
        e[k] = np.sum(totw[idx] * (t2 * np.sum(C ** 2, 1) + ((C + np.eye(len(z))) ** 2) @ (n_u * e1[idx])))
    return [100 * (e[k] / e['best'] - 1) for k in ('drop latest', 'as mature')]
rng = np.random.default_rng(252)
B = np.array([prices(rng.integers(0, J, J)) for _ in range(2000)])
print('point: drop latest %.2f, as mature %.2f' % tuple(prices(np.arange(J))))
for i, k in enumerate(('drop latest', 'as mature')):
    print('%-12s 95%% percentile interval %.1f - %.1f' % (k, *np.percentile(B[:, i], [2.5, 97.5])))
print('premium share of the five largest companies %.1f%%' % (100 * np.sort(totw)[-5:].sum() / totw.sum()))

# (2) later accident years: add one-noise-level rules to run() of article3-outside.py
s = src[src.index('def run(unit,rounds,own=False):'):src.index('run(1,5); run(1,200)')]
s = s.replace("acc={'wp':[], 'mat':[], 'matonly':[]}; wts=[]", "acc={k:[] for k in ('wp','mat','matonly','w1','wp1','coll')}; wts=[]")
s = s.replace("        wts.append(prem/prem.sum()/4)", """        def onelevel(v):
            vj=np.bincount(g,v,n); mj=np.bincount(g,v*U,n)/vj
            nu_=np.sum(v*(U-mj[g])**2)/(len(U)-n)
            V=vj.sum(); mb=np.sum(vj*mj)/V
            t=max(0,(np.sum(vj*(mj-mb)**2)-(n-1)*nu_)/(V-np.sum(vj**2)/V))
            om=1/(t+nu_/vj); m=np.sum(om*mj)/om.sum(); z=t/(t+nu_/vj)
            return z*mj+(1-z)*m
        acc['w1'].append((onelevel(w)-tgt)**2); acc['wp1'].append((onelevel(w*p_)-tgt)**2); acc['coll'].append((base[1]-tgt)**2)
        wts.append(prem/prem.sum()/4)""")
s = s.replace("    print('unit',unit", """    print('later years, 1000 x squared error; difference to the fitted wp rule (paired SE as in the article; clustered by company)')
    print('  fitted year part, volume wp  %.2f' % (1000*tot['wp']))
    for k,lab in (('w1','one noise level, w'),('wp1','one noise level, wp'),('coll','collective mean only')):
        d_=E[k]-E['wp']; D_=np.sum(wt*d_)
        print('  %-28s %.2f  diff %.2f  se %.2f  clustered %.2f'%(lab,1000*tot[k],1000*D_,2000*math.sqrt(np.sum(wt**2*(d_-D_)**2)),1000*math.sqrt(np.sum(np.sum((wt*(d_-D_)).reshape(4,-1),0)**2))))
    return
    print('unit',unit""")
exec(s, env); env['run'](1, 5)
