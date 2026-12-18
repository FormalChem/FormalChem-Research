import numpy as np, json, sys
from gmpy2 import mpq as Q
from math import factorial as fac, comb
from pathlib import Path
from scipy.optimize import minimize
sys.path.insert(0,'../be_dianion_breakthrough')
import slater
# Radial primitives u(r)=r^n exp(-a*r), angular functions 1,sqrt(3)*x_i/r with normalized sphere measure.
power=np.array([1,1,2,2,2,2])
ang=np.array([0,0,0,0,1,1])
I,J=np.triu_indices(6)
def radial(z,x,exact=False,extra=False):
 a=np.array(x[:6],dtype=object if exact else float)
 q=Q(1) if exact else 1.
 n=power[:,None]+power
 b=a[:,None]+a
 def mom(m):return np.array([[fac(int(t)) for t in r] for r in m])/b**(m+1)
 S=mom(n)*(ang[:,None]==ang)
 H=(((power[:,None]*power+ang*(ang+1))*mom(n-2)-(power[:,None]*a+a[:,None]*power+2*z)*mom(n-1)+a[:,None]*a*mom(n))/2)*(ang[:,None]==ang)
 u,v,w,p,y=x[6:11]
 C=np.array([[q,u,0,v,0,0],[0,w,q,p,0,0],[0,0,0,0,q,y]],dtype=a.dtype)
 if extra:C=np.vstack([C,[0,q,0,0,0,0],[0,0,0,0,0,q]])
 for i in range(len(C)):
  for j in range(i): C[i]-=C[j]*((C[i]@S@C[j])/(C[j]@S@C[j]))
 M=C@S@C.T
 norms=M.diagonal()
 h=C@H@C.T
 D=C[:,None,I]*C[None,:,J]+C[:,None,J]*C[None,:,I]*(I!=J)
 D=D.reshape(len(C)**2,-1)
 R=[]
 for l in range(3):
  idx=np.where([ang[I]==ang[J],ang[I]!=ang[J],ang[I]*ang[J]>0][l])[0]
  A=a[I[idx]]+a[J[idx]]
  t=power[I[idx]]+power[J[idx]]
  e=t-l-1; f=t+l
  # x=r-s, y=s. Integrate x^k y^(e+f-k) on the positive quadrant.
  L=A[:,None]+A
  tri=0
  for k in range(int(max(e))+1):
   num=np.array([comb(int(i),k)*fac(k) for i in e])
   m=e[:,None]+f-k
   coeff=np.array([[fac(int(i)) for i in row] for row in m])
   tri=tri+(num/A**(k+1))[:,None]*coeff/L**(m+1)
  d=D[:,idx]
  R.append((d@(tri+tri.T)@d.T).reshape((len(C),)*4))
 return norms,h,R,C
def energy(z,x,exact=False):
 s,h,(r,a,b),C=radial(z,x,exact)
 H=[h[i,i]/s[i] for i in range(3)]
 def J(i,j): return r[i,i,j,j]/(s[i]*s[j])
 def K(i,j): return (a[i,j,i,j]/3 if j==2 else r[i,j,i,j])/(s[i]*s[j])
 core=2*H[0]+J(0,0)
 E=core+2*H[1]+J(1,1)+4*J(0,1)-2*K(0,1)
 p=H[2]+2*J(0,2)-K(0,2);F2=b[2,2,2,2]/s[2]**2
 if z==4 and len(x)>11:
  B=core+2*p+J(2,2)+2*F2/5
  t=x[11]
  return (E+6*t*K(1,2)+3*t*t*B)/(1+3*t*t)
 m=z-4
 return E+m*(p+2*J(1,2)-K(1,2))+comb(m,2)*J(2,2)-(comb(min(m,3),2)+comb(max(0,m-3),2))*F2/5
def optimize(z,mix):
 init=[z-.4,1.6*z,.29*z-.15,.50*z,.30*z-.25,.58*z,.1,.01,.1,.25,.25]
 if mix:init+=[-.16]
 bounds=[(.5*z,1.5*z),(z,4*z),(.1*z,.6*z),(.2*z,1.2*z),(.1*z,.7*z),(.2*z,1.5*z)]+[(-6,6)]*5+([(-1,0)] if mix else [])
 def objective(x):return energy(z,x)
 res=minimize(objective,init,method='L-BFGS-B',bounds=bounds,options={'maxiter':180,'ftol':1e-12,'gtol':1e-7})
 x=[Q(round(v*100000),100000) for v in res.x]
 E=energy(z,x,True);base=slater.neutral(z)
 print(z,mix,float(E),float(base),res.nfev,flush=True)
 return dict(params=[str(t) for t in x],energy=str(E),Ha=float(E),single_zeta=str(base),single_zeta_Ha=float(base),nfev=res.nfev,optimizer=str(res.message))
if __name__=='__main__':
 D={}
 for z in [10,4,5,6,7,8,9]:
  D[z]=optimize(z,z==4)
  if z==4:D['Be_det']=optimize(4,False)
  Path('sto.json').write_text(json.dumps(D,indent=2))
