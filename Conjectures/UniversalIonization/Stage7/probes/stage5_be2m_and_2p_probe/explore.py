import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import minimize
def evaluate(x,k=6,size=650,box=12,full=False):
 a=x[0]; mass,radii=np.array(x[1:]).reshape(2,-1)
 def K(r,t):
  v=r[:,None]**2+t**2+2*a*a
  return (1+a*a/v)/np.sqrt(v)
 h=box/(size+1);r=h*np.arange(1,size+1)
 v=K(r,radii)@mass-.75/np.sqrt(2*(r*r+a*a))
 const=mass@K(radii,radii)@mass/2
 off=np.full(size-1,-.5/h**2)
 e=[eigh_tridiagonal(v+1/h**2-4/r+l*(l+1)/(2*r*r),off,select='i',select_range=(0,2),eigvals_only=True) for l in [0,1]]
 result=sum(sorted(list(e[0])*2+[e[1][0]]*6)[:k])-const
 return result if not full else (result,e,const)
if __name__=='__main__':
 for k in [6,5,4,3]:
  res=minimize(lambda x:-evaluate(x,k),[.7,2,1,k-3,.3,2,8],bounds=[(.01,5)]+[(0,9)]*3+[(0,12)]*3,method='L-BFGS-B')
  print(k,res.x,evaluate(res.x,k,6000,full=True),flush=True)
