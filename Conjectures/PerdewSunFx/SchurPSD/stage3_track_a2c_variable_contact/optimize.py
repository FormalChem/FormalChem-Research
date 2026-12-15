"""Search only. The rational replay in certificates.py is independent of this fit."""
import sys
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / 'stage3_track_a2_nonlocal_palsson'))
from kernels import K, W, ALPHA2


def fit():
    # Extra high frequencies, nonnegative masses. Smooth the positive part
    # by sqrt(q^2 + eta^2) / 2, then continue at finer resolution.
    freq = np.r_[K, np.arange(48., 67., 3.)]
    weights = np.r_[W, np.zeros(len(freq)-len(K))]
    z = np.r_[freq,weights]
    bounds = [(k-.95,k+.95) for k in freq]+[(0.,15.)]*len(freq)
    for n,eta,it in [(4000,.002,250),(12500,.00012,250),(30000,.00001,200)]:
        u = ((np.arange(n)+.5)*6/n)[:,None]
        du = 4*np.pi*6/n
        def objective(z):
            k,w = np.split(z,2)
            m = k*u
            s = np.sin(m)
            q = .5-ALPHA2*u[:,0]+s@(w/k)
            t = np.hypot(q,eta)
            g = (.5*du)*(1+q/t)*u[:,0]
            v = g@s/k
            return .5*du*(u[:,0]@(q+t)), np.r_[(w/k)*((g*u[:,0])@np.cos(m)-v), v]
        result = minimize(objective,z,bounds=bounds,jac=True,method='L-BFGS-B',
                          options={'maxiter':it,'ftol':1.e-14,'maxcor':30})
        z = result.x
        print(n,result.message,result.fun)
    print([(round(float(k),6),round(float(w),6)) for k,w in zip(*np.split(z,2)) if w>1.e-6])


if __name__=='__main__':
    fit()
