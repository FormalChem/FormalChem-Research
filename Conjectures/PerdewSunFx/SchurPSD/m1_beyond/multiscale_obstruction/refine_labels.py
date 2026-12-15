"""Transfer the smooth label solution to a finer spline grid as a numerical starting point."""
from smooth import HERE
import numpy as np

if __name__=='__main__':
    z=np.load(HERE/'cubic_fit.npz')
    h=.095;n=27
    r=z['r']
    old=z['x'][:-1].reshape(-1,len(r))
    new=np.zeros((n+1,len(r)))
    new[0]=old[0]
    oldh=float(z['h'])
    for i in range(len(r)):
        new[1:,i]=h/oldh*np.interp(np.arange(n)*h,np.arange(len(old)-1)*oldh,old[1:,i],right=0)
    np.savez(HERE/'fine_seed.npz',x=np.r_[new.ravel(),z['x'][-1]],h=h,nb=n,radial=int(z['radial']),
             r=r,sigma=z['sigma'],tau=z['tau'],cubic=True)
