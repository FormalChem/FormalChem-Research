import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import minimize
from math import comb
def evaluate(x,k=6,size=650,box=12,full=False,degree=1):
 a,L=x[:2]; mass,radii=np.array(x[2:]).reshape(2,-1)
 f=[comb(2*j,j)/4**j for j in range(degree+1)]
 def K(r,t):
  s=r[:,None]**2+t**2
  v=L*(s+2*a*a)
  c=1-s/v; d=2*r[:,None]*t/v
  return sum(f[j]*comb(j,l)*c**(j-l)*d**l/(l+1) for j in range(degree+1) for l in range(0,j+1,2))/np.sqrt(v)
 h=box/(size+1);r=h*np.arange(1,size+1)
 v=K(r,radii)@mass-sum(f)/2/np.sqrt(2*L*(r*r+a*a))
 const=mass@K(radii,radii)@mass/2
 off=np.full(size-1,-.5/h**2)
 e=[eigh_tridiagonal(v+1/h**2-4/r+l*(l+1)/(2*r*r),off,select='i',select_range=(0,2),eigvals_only=True) for l in [0,1]]
 result=sum(sorted(list(e[0])*2+[e[1][0]]*6)[:k])-const
 return result if not full else (result,e,const)
if __name__=='__main__':
 for degree,k in [(1,6),(3,6),(5,6),(1,5),(1,4),(1,3)]:
  res=minimize(lambda x:-evaluate(x,k,size=520,degree=degree),[.37,1.1,1.7,1.6,k-3,.3,1.5,5],bounds=[(.01,5),(1,5)]+[(0,9)]*3+[(0,12)]*3,method='L-BFGS-B',options={'maxiter':100})
  print(degree,k,res.x,evaluate(res.x,k,6000,full=True,degree=degree),flush=True)
