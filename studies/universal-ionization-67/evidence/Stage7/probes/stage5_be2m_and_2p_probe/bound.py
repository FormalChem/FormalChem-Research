import json,sys
from pathlib import Path
import numpy as np
from scipy.linalg import eigh_tridiagonal
import gmpy2 as g
from gmpy2 import mpq as Q
from flint import arb,ctx
ctx.prec=95
sys.path.insert(0,'../be_dianion_breakthrough')
from radial import inertia
S=10**14
def F(v):return int(v.numerator//v.denominator)
def C(v):return -F(-v)
def A(v):return arb(int(v.numerator))/int(v.denominator)
def lower(v):return Q(int((v*S).lower().floor().unique_fmpz()),S)
def upper(v):return -lower(-v)
def choose(z,n,ims,outer,boost):
 m,u=np.array(z).reshape(2,-1);M=len(m)
 t=[4*Q(i,M)**2 for i in range(M+1)]
 X=[(a*a+a*b+b*b)/3 for a,b in zip(t,t[1:])]
 U=[Q(round(v*10**6),10**6) for v in u];P=[Q(round(v*10**6),10**6) for v in m]
 W=[lower(2*A(b-a)*(-A(v)).exp()/arb.pi().sqrt()) for a,b,v in zip(t,t[1:],U)]
 assert min(W)>0
 x,w,u,m=[np.array(list(map(float,k))) for k in [X,W,U,P]]
 h=.003 if outer==12 else .012;r=np.arange(h,outer-h/2,h)
 y=r[:,None]**2*x;G=np.exp(-y);D=(3-2*y)*G
 potential=(G*m-.5*G**2)@((1+u)*w)-(G**2*y)@w-float(ims)*(r>=6)
 const=sum(b*(1+d)*c*c/2 for b,c,d in zip(W,P,U))
 lmb=np.zeros_like(x);eta=0.
 for step in range(4):
  pot=potential+D@lmb-4/r
  kinetic=(1-eta)/h**2
  rows=[];spectra=[]
  for l in range(2):
   ev,vec=eigh_tridiagonal(pot+kinetic+(1-eta)*l*(l+1)/2/r**2,np.full(len(r)-1,-kinetic/2),select='i',select_range=(0,2))
   spectra.append(ev)
   for j,v in enumerate(ev):
    rows.extend([(v,vec[:,j]**2)]*(4*l+2))
  occ=sorted(rows,key=lambda p:p[0])[:n]
  if step==3:break
  rho=sum(t[1] for t in occ)
  T=(sum(v[0] for v in occ)-rho@pot)/(1-eta)
  lmb=(rho@D)*x*w/(4*n*T)*boost
  eta=2*n*np.sum(lmb**2/(x*w))
 L=[Q(round(v*10**12),10**12) for v in lmb]
 loss=2*n*sum(l*l/(w*x) for l,w,x in zip(L,W,X))
 assert loss<1
 coeff=[(x,w*(1+u)*m+3*l,-2*l,-w*(1+u)/2,-w) for x,w,u,m,l in zip(X,W,U,P,L)]
 return coeff,loss,const,spectra,L
def cells(coeff,nsub,end,ims):
 grid=[Q(0),Q(1,4096)]
 while grid[-1]<end:
  a=grid[-1];b=min(2*a,Q(end))
  if a<6<b:b=Q(6)
  grid.extend(a+(b-a)*j/nsub for j in range(1,nsub+1))
 out=[]
 data=[tuple(map(A,row)) for row in coeff]
 def point(r):
  rr=A(r*r);val=arb(0)
  for x,a,b,c,d in data:
   y=x*rr;g=(-y).exp()
   val+=((a+b*y)+(c+d*y)*g)*g
  return lower(val)
 v0=point(grid[0])
 for l,r in zip(grid,grid[1:]):
  v1=point(r);h=r-l
  left=A(l*l);right=A(r*r)
  total=arb(0)
  for x,a,b,c,d in data:
   y=x*right;g=(-x*left).exp()
   total+=2*x*g*(abs(b-a)+y*(abs(2*a-5*b)+2*abs(b)*y)+g*(abs(d-2*c)+y*(abs(8*c-10*d)+8*abs(d)*y)))
  err=upper(total)*h*h/8+(ims if l>=6 else 0)
  out.append((l,r,v0-err,v1-err));v0=v1
 assert min(out[0][2:])>=0
 return out
def interval(v):
 return int(v.numerator//v.denominator),int(-((-v.numerator)//v.denominator))
def sturm(mesh,loss,l,t,neumann):
 h=mesh[0][1];K=(1-loss)/2
 edge=(K-4*h-max(t,0)*h*h/2)/h
 assert edge>0
 diag=[interval(S*edge)];off=[]
 for a,b,u,v in mesh[1:]:
  m=(a+b)/2;h=b-a
  ang=K*l*(l+1)/m**2
  left=u-4/a+ang*(1+h/m)-t;right=v-4/b+ang*(1-h/m)-t
  if min(left,right)>=0 and max(left,right)*h*h>=K/2: left=right=Q(0)
  c=max(abs(left),abs(right))
  eps=max(Q(1,10**8),c*h*h/(8*K))
  assert c*(1+1/eps)*h*h<9*K
  left-=c*eps;right-=c*eps
  x,y=interval(S*(K/h+h*(3*left+right)/12))
  diag[-1]=(diag[-1][0]+x,diag[-1][1]+y)
  diag.append(interval(S*(K/h+h*(left+3*right)/12)))
  off.append(interval(S*(h*(left+right)/12-K/h)))
 return inertia(diag,off) if neumann else inertia(diag[:-1],off[:-1])
def certify(key,sub=160,end=12,boost=1):
 data=json.load(open('laplace.json'))[key]
 n=data['n'];ims=Q(355,113)**2/200 if data['ims'] else Q(0)
 coeff,loss,const,ev,L=choose(data['z'],n,ims,end,boost)
 mesh=cells(coeff,sub,end,ims)
 tail=None
 if end>12:
  tail= -Q(4,end)
  for x,a,b,c,d in coeff:
   y=x*end**2
   # y exp(-y) <= (y0+1)exp(-y0) for y>=y0
   e=upper((-A(y)).exp())
   tail+=min(0,a)*e-abs(b)*(y+1)*e-(abs(c)+abs(d)*(y+1))*e**2
  print('tail',float(tail),flush=True)
 rows=[];choices=[]
 for l,j in [(0,0),(0,1),(0,2),(1,0)]:
  t=Q(round(ev[l][j]*1e5),100000)-Q(1,5000)
  if tail is not None:t=min(t,Q(F(tail*100000),100000))
  step=Q(1,5000)
  while (idx:=sturm(mesh,loss,l,t,tail is not None))>j:
   t-=step;step*=2
  rows.append([l,j,str(t),idx,float(ev[l][j])])
  choices.extend([t]*(2 if j<2 and not l else n))
 E=sum(sorted(choices)[:n])-const
 print(key,float(E),rows,flush=True)
 return dict(key=key,n=n,box=end,tail_lower=str(tail),IMS=str(ims),subdivisions=sub,loss=str(loss),constant=str(const),lambda_list=list(map(str,L)),sturm=rows,lower=str(E),Ha=float(E),boost=boost)
if __name__=='__main__':
 D={}
 for key in ['6_0','6_1','5_1','4_1','3_1']:
  D[key]=certify(key,192 if key=='6_0' else 112)
  Path('bounds.json').write_text(json.dumps(D,indent=2))
