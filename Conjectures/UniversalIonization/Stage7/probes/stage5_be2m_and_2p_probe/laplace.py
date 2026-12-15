import numpy as np
from scipy.optimize import minimize
from scipy.linalg import eigh_tridiagonal
import json
from pathlib import Path
def solve(n,sz=1200,M=72,box=12,start=None,cut=4,ims=0):
 r=box*np.arange(1,sz+1)/(sz+1)
 h=box/(sz+1)
 t=cut*(np.arange(M+1)/M)**2
 a,b=t[:-1],t[1:]
 x=(a*a+a*b+b*b)/3
 w=2*(b-a)/np.sqrt(np.pi)
 s=r[:,None]**2*x
 G=np.exp(-s)
 B=s*G**2
 c=np.full(sz-1,-.5/h**2)
 def evalfit(z,full=False):
  m,u=z.reshape(2,-1)
  W=w*np.exp(-u)
  D=G*m-.5*G**2
  V=D@((1+u)*W)-B@W
  C=np.sum(.5*(1+u)*W*m*m)
  A=1/h**2-4/r+V-ims*(r>=6)
  e=[]
  for l in [0,1]:
   ev,vec=eigh_tridiagonal(A+l*(l+1)/2/r**2,c,select='i',select_range=(0,2))
   for j in range(3):e.extend([(ev[j],l,j,vec[:,j]**2)]*(4*l+2))
  rows=sorted(e,key=lambda r:r[0])[:n]
  rho=sum(i[-1] for i in rows)
  value=sum(i[0] for i in rows)-C
  if full:return value,C,[(i[0],i[1],i[2]) for i in rows]
  dm=(rho@G-m)*(1+u)*W
  du=(rho@B-u*(rho@D-.5*m*m))*W
  return -value,-np.r_[dm,du]
 init=np.r_[2*np.exp(-.13*x)+(n-2)*np.exp(-6*x),.25*x]
 scale=np.sqrt(w)
 res=minimize(evalfit,init if start is None else start,jac=True,method='L-BFGS-B',bounds=[(0,n)]*M+[(0,22)]*M,options={'maxiter':220,'ftol':1e-12,'maxcor':25})
 return res.x,evalfit(res.x,True)
if __name__=='__main__':
 D={}
 for n in [6,5,4,3]:
  for ims in [0,.049349]:
   z,vals=solve(n,ims=ims)
   print(n,ims,vals,flush=True)
   D[f'{n}_{int(ims>0)}']=dict(z=z.tolist(),n=n,ims=ims,values=vals)
   Path('laplace.json').write_text(json.dumps(D,indent=2))
