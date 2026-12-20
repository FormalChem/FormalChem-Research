import sys,json
sys.path.insert(0,'../stage3_ne14_and_be2m_opt')
import ne_probe as p
import numpy as np, gmpy2 as g
from fractions import Fraction as F
from scipy.optimize import linprog
from pathlib import Path
terms=[(k,l) for k in range(1,17) for l in range(17)]
def grid(m):
 u,w=np.meshgrid(np.linspace(0,1,m+1),np.linspace(0,1,m+1))
 ok=(u<1)|(w<1)
 u,w=u[ok],w[ok]
 return u,w,(1-u*u/2)/np.sqrt(1-u*u*w),p.dictionary(u,w,terms)
def run(n,m,M):
 u,w,rhs,A=M
 sol=linprog(rhs,A_ub=-A.T,b_ub=np.full(len(terms),.9999999),A_eq=np.ones((1,len(u))),b_eq=[n-1],method='highs',options={'threads':1,'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
 if not sol.success: raise ValueError(sol.message)
 s=[[F(round(m*u[i]),m),F(round(m*w[i]),m),F(round(10**12*sol.x[i]),10**12)] for i in np.flatnonzero(sol.x>1e-11)]
 s[-1][2]+=n-1-sum(t for _,_,t in s)
 assert min(t for _,_,t in s)>0
 P=[p.legendre_values(2*y-1,16) for x,y,t in s]
 moments=[sum(t*x**k*v[l] for (x,y,t),v in zip(s,P)) for k,l in terms]
 assert min(moments)>=-1
 bound=sum(t*(1-x*x/2)/p.sqrt_floor(1-x*x*y,10**14) for x,y,t in s)
 b=F(g.ceil(g.mpq(bound.numerator,bound.denominator)*10**8),10**8)
 assert b>=bound
 print(n,float(b),float(b+1-(n-2 if n!=14 else 10)),flush=True)
 return dict(outer=n,gamma_upper=str(b),min_moment=str(min(moments)),support=[[str(i) for i in a] for a in s],grid=m,term_range=[[1,16],[0,16]],active_minorant_numeric=[[k,l,-v] for (k,l),v in zip(terms,sol.ineqlin.marginals) if v< -1e-8])
if __name__=='__main__':
 M=grid(80)
 D={}
 for n in [14,13,8,7,9,10,11,12]:
  D[n]=run(n,80,M)
  Path('dual.json').write_text(json.dumps(D,indent=2))
