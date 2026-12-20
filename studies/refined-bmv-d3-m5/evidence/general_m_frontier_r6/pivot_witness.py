"""Look for genuine negative Newton coefficients using exact PSD scaled Laplacians."""
from fractions import Fraction as Q
from math import log,prod
import json
import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp
from pivot_search import coefficient_rows
from quintic import laplacian_rows,SLOTS

def find(n):
    rows,k=coefficient_rows(n)
    layout=[(s,eg+(s[0],s[1]),c) for eg,r in laplacian_rows().items() for s,c in r.items() if c]
    layout=[(SLOTS.index(s),list(e[:2])+list(e[3:]),c) for s,e,c in layout]
    rng=np.random.default_rng(7001)
    candidates=[i for i,r in enumerate(rows) if any(r)]
    rng.shuffle(candidates)
    for num,i in enumerate(candidates[:180]):
        raw=[(e,c*rows[i][s]) for s,e,c in layout if c*rows[i][s]]
        ex=np.array([e for e,c in raw])
        v=np.array([log(abs(c)) for e,c in raw])
        p=np.array([c>0 for e,c in raw])
        if np.all(p) or not np.any(p):
            continue
        def score(t):
            w=v+ex@t
            a,b=logsumexp(w[p]),logsumexp(w[~p])
            return a-b,np.exp(w[p]-a)@ex[p]-np.exp(w[~p]-b)@ex[~p]
        for seed in [np.zeros(7),rng.uniform(-6,6,7)]:
            res=minimize(score,seed,jac=True,bounds=[(-16,16)]*7,method='L-BFGS-B',options={'maxiter':75,'ftol':1e-14})
            if res.fun>=-1e-8:
                continue
            xx=[Q.from_float(float(np.exp(z))).limit_denominator(10**9) for z in res.x]
            for den in (1,4,32,1000,10**6,10**9):
                x=[z.limit_denominator(den) for z in xx]
                value=sum(c*prod(t**a for t,a in zip(x,e)) for e,c in raw)
                if value<0:
                    return dict(n=n,index=divmod(i,len(k[1])),variables=list(map(str,x)),value=str(value))
    return dict(n=n,candidates=min(len(candidates),180),negative_witness=None)

if __name__=='__main__':
    import sys
    print(json.dumps(find(int(sys.argv[1]))),flush=True)
