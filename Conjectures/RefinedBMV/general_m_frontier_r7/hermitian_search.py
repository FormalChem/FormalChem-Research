"""Independent indefinite-matrix search at (6,6), with analytic trace gradients."""
import numpy as np
from scipy.optimize import minimize
from math import comb
import json
from pathlib import Path
HERE=Path(__file__).resolve().parent

def value(a,B):
    d=len(a);I=np.eye(d);v=[I]+[np.zeros_like(B) for _ in range(6)]
    for _ in range(11):
        v=[a[:,None]*h+(B@v[i-1] if i else 0) for i,h in enumerate(v)]
    lhs=(np.trace(a[:,None]*v[6]+B@v[5])).real/924
    root=np.sqrt(a);C=root[:,None]*B*root
    C5=np.linalg.matrix_power(C,5)
    rhs=np.trace(C5@C).real
    dB=12/924*v[5]-6*root[:,None]*C5*root
    # logarithmic spectral gradient (well-defined even when some a vanish)
    da=12/924*a*v[6].diagonal().real-6*(C5@C).diagonal().real
    return lhs-rhs,dB,da,lhs,rhs

def run():
    rng=np.random.default_rng(7466)
    summaries=[]
    for complex_ in (False,True):
        for d in (3,4,5,6):
            iu=np.triu_indices(d,1);ed=len(iu[0]);best=1e20;rand=1e20;candidate=None;indefinite_initial=0;indefinite_end=0
            def fun(x,details=False):
                a=np.exp(x[:d]);b=x[d:d+d];o=x[2*d:2*d+ed].astype(complex)
                if complex_:o+=1j*x[2*d+ed:]
                B=np.diag(b.astype(complex));B[iu]=o;B[(iu[1],iu[0])]=o.conj()
                s=np.linalg.norm(B);B/=s
                val,G,H,lhs,rhs=value(a,B)
                # Scale out both norms and the commutator, removing commuting flat zeros.
                gaps=a[:,None]-a
                sep=(abs(B)**2*gaps**2).sum();sn=(a**2).sum()
                if sep<1e-15:return (1.,np.zeros_like(x)) if not details else (1.,a,B)
                den=sep*sn**2
                rat=val/den
                if details:return rat,a,B
                gb=(G-rat*sn**2*2*B*gaps**2)/den
                gb=(gb-(gb.conj()*B).sum().real*B)/s
                ha=(H-rat*(4*sn**2*a*(gaps*abs(B)**2).sum(axis=1)+4*sep*sn*a**2))/den
                return rat,np.r_[ha,gb.diagonal().real,2*gb[iu].real,2*gb[iu].imag if complex_ else []]
            for it in range(32):
                x=rng.normal(size=2*d+ed*(1+complex_))
                x[:d]=rng.uniform(-6,0,d)
                initial,_,initial_B=fun(x,True);rand=min(rand,initial)
                eigen=np.linalg.eigvalsh(initial_B);indefinite_initial+=int(eigen[0]<0<eigen[-1])
                opt=minimize(fun,x,jac=True,method='L-BFGS-B',bounds=[(-8,0)]*d+[(-5,5)]*(len(x)-d),options={'maxiter':70,'ftol':1e-14,'gtol':1e-10})
                v,a,B=fun(opt.x,True)
                eigen=np.linalg.eigvalsh(B);indefinite_end+=int(eigen[0]<0<eigen[-1])
                if v<best:
                    best=v;candidate=(a.tolist(),B.real.tolist(),B.imag.tolist())
                if v < -1e-7:break
            res=dict(d=d,complex=complex_,starts=it+1,indefinite_initial=indefinite_initial,indefinite_final=indefinite_end,min_initial=float(rand),min_optimized=float(best),best=candidate)
            summaries.append(res);print(d,complex_,rand,best,flush=True)
    (HERE/'hermitian_search.json').write_text(json.dumps(summaries)+'\n')

if __name__=='__main__':run()
