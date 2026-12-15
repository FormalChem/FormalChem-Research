from replay import *
from scipy.special import eval_legendre
from opt import pairs,profile
def tri(rec,n,h):
    f,N,J,pri=[rec[k] for k in ('case','N','J','pri')]
    a,b,d,w,z,m=pairs(f,N,n,h)
    a0=profile(f,N,np.zeros(1))[0]
    def mu(a):
        t=a/a0
        return a*sum(comb(pri,l)*t**l*(1-t)**(pri-l)*v for l,v in enumerate(rec['mu']))
    total=m@mu(z)
    s=(1+roots_legendre(n)[0])/2
    x=np.outer(s,s).ravel()[:,None]
    y=np.repeat(s,n)[:,None]
    def basis(a):
        return np.column_stack([eval_legendre(l,2*a/a0-1)*np.sqrt(a) for l in range(J)])
    A=basis(a);B=basis(b)
    g=np.stack([np.sum((A@H)*(B@H),axis=1) for H in rec['H']])
    for sl in np.array_split(np.arange(len(d)),n//2):
        c=(x[sl]**2+y[sl]**2-d[sl]**2)/(2*x[sl]*y[sl])
        F=np.polynomial.legendre.legval(c,g[:,sl,None],tensor=False)
        total+=np.sum(w[sl]*np.maximum(0,1+d[sl]*(2*F-mu(a[sl])-mu(b[sl]))))
    return total
if __name__=='__main__':
    out=[]
    for f,N in CASES:
        rec=wider(f,N)
        row=dict(case=f,N=N,n=128,h=238,C=tri(rec,128,238))
        print(row,flush=True)
        out.append(row)
    (ROOT/'finer.json').write_text(json.dumps(out,allow_nan=False))
