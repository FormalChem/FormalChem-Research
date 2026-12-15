import sys
sys.path.insert(0,'../stage3_ne14_and_be2m_opt')
import be_certify as bc
from be_probe import BASELINE
from probe_screened_bf import field, solve_field, fill,core_localization,sqrt_bounds
from fractions import Fraction as F
from bound import Q,choose,cells,json,np,Path
from scipy.optimize import minimize
def optimize():
 r=np.linspace(0,12,601)
 wp=field(r,*BASELINE)
 K=72
 t=4*(np.arange(K+1)/K)**2
 a,b=t[:-1],t[1:]
 x=(a*a+a*b+b*b)/3
 w=2*(b-a)/np.sqrt(np.pi)
 y=r[:,None]**2*x
 G=np.exp(-y)
 B=y*G**2
 def primal(p,output=False):
  m=p@G
  diag=p@B
  H=m*m-p@(G**2)
  u=np.where(H<=1e-14,25,np.minimum(25,2*diag/np.maximum(1e-14,H)))
  W=w*np.exp(-u)
  v=(G*m-.5*G**2)@((1+u)*W)-B@W-wp
  bound=p@v-.5*np.sum(W*(1+u)*m*m)+7.6734
  return (m,u,v,bound) if output else (bound,v)
 # Frank-Wolfe with fully corrective support optimization
 p=np.zeros(len(r));p[100]=6
 support=[100]
 for i in range(120):
  m,u,v,bound=primal(p,True)
  j=int(np.argmin(v))
  if j in support or p@v-6*v[j]<.00002:break
  support.append(j)
  def obj(x):
   y=np.zeros(len(r));y[support]=x
   a,b=primal(y)
   return a,b[support]
  res=minimize(obj,p[support],jac=True,method='SLSQP',bounds=[(0,6)]*len(support),constraints=[dict(type='eq',fun=lambda q:q.sum()-6,jac=lambda q:np.ones_like(q))],options={'ftol':1e-12,'maxiter':120})
  p[support]=res.x
 print('pointwise',bound,6*min(v)-p@v,flush=True)
 return np.r_[m,u]
if __name__=='__main__':
 a=F(8,5);params=((F(5547,1000),F(1671,1000)),)
 z=optimize();coef,loss,C0,ev,L=choose(z,6,0,12,0)
 box,curv,(clo,chi)=bc.field_enclosure(a,'plummer',params)
 cells0=cells(coef,116,12,Q(0))
 # upper Plummer field at grid points via exact enclosure, lower Laplace interpolant.
 grid=[F(0)]+[F(int(b.numerator),int(b.denominator)) for _,b,_,_ in cells0]
 boxes=[box(r) for r in grid]
 gaps=[]
 for i,(l,r,u,v) in enumerate(cells0):
  toF=lambda x:F(int(x.numerator),int(x.denominator))
  gaps.append(min(toF(u)-boxes[i][1],toF(v)-boxes[i+1][1])-curv*(grid[i+1]-grid[i])**2/8)
 residual=clo-toF(C0)+6*min(gaps)
 print('residual',float(residual),flush=True)
 assert residual>0
 correction,info=residual,{"method":"uniform lower bound on residual gives G upper I/residual"}
 print('core correction',float(correction),flush=True)
 levels=solve_field(*BASELINE,size=6400,max_ell=3,levels=6)
 lower=[];upper=[];logs=[]
 for l in range(4):
  row=[];up=[]
  for side in [False,True]:
   parts=bc.pieces(grid,boxes,curv,l,side)
   for j in range(([5,5,3,1] if not side else [2,1,1,1])[l]):
    t=F(round(levels[l][j]*1e4),10000)+(1 if side else -1)*F(1,1000)
    step=F(1,1000)
    while ((idx:=bc.sturm_count(parts,t,side))>j)!=side:
     t+=step*(1 if side else -1);step*=2
    (up if side else row).append(t)
    logs.append([side,l,j,str(t),idx])
  lower.append(row);upper.append(up)
  print(l,list(map(float,row)),flush=True)
 base,occ=fill(lower,6);base-=chi
 rows=[]
 from math import comb
 for dim in [(3,2,0),(4,3,0),(4,4,0),(4,3,2),(4,4,2)]:
  rank=comb(2*(dim[0]-1+3*dim[1]+5*dim[2]),4)
  exc=min([lower[l][v] for l,v in enumerate(dim)]+[lower[3][0]])
  hole=lower[0][0]+fill([lower[0][1:]]+lower[1:],5)[0]-chi
  comp=min(base-occ[-1][0]+exc,hole)
  floor=min(base+correction,comp)
  ceiling=base-occ[-1][0]+exc
  # excluded excitation is an exact Hscr eigenvector and is killed by P G^-1 P.
  cap=2*upper[0][0]+2*upper[0][1]+upper[1][0]+upper[3 if dim[2] else 2][0]-clo
  rows.append(dict(shells=dim,rank=rank,first_excluded=str(exc),core_hole=str(hole),complement=str(comp),projected=str(base+correction),BF_lower=str(floor),Ha=float(floor),BF_upper=str(cap),cap_Ha=float(cap)))
 out=dict(z=z.tolist(),subdivisions=116,plummer_C=list(map(str,[clo,chi])),auxiliary_C=str(C0),min_gap=str(min(gaps)),uniform_residual=str(residual),localization=info,correction=str(correction),base=str(base),sturm=logs,bases=rows)
 Path('plummer.json').write_text(json.dumps(out,indent=2))
