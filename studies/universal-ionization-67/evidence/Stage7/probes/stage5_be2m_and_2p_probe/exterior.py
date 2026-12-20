import sys,json
sys.path.insert(0,'../be_dianion_breakthrough')
from radial import count,finite_difference
from fractions import Fraction as Q
from pathlib import Path
from math import floor
def sturm(z,n,beta,b=Q(0),setting=None,sub=160):
 out=[]; vals=[]
 for ell,num in enumerate([3,2,1]):
  est=finite_difference(z,None if beta is None else float(beta),ell,start=float(b),n=4900,levels=num,screening=setting)
  th=[]
  for j in range(num):
   guess=est[j] if j<len(est) else 0
   t=Q(min(floor(1000*(guess-.017*abs(guess)-.002)), -25 if beta is None else -382),1000)
   step=Q(3,1000)
   while (c:=count(z,beta,ell,t,lower=True,start=b,subdivisions=sub,screening=setting))>j:
    t-=step;step*=2
   th.append([str(t),c]);vals.extend([t]*(2+4*ell))
   if j>=len(est): break
  vals.extend([t]*n)
  out.append(th)
 return dict(lower=str(sum(sorted(vals)[:n])),threshold_negative_index=out,subdivisions=sub)
if __name__=='__main__':
 D={}
 for z in [10,5,6,7,8,9]:
  n=z+3+(z==10)
  b=Q(9,50) if z==5 else Q(7,50)
  scale=4*b
  tangent=Q(3) if z==5 else Q(n-3,2)
  beta=Q(11,25) if z==5 else Q(7,50)
  ex=sturm(z,n,None,b,(0,b,Q(0),scale,tangent))
  wei=sturm(z,n,beta)
  E=Q(ex['lower'])-tangent**2/(2*scale)
  D[z]=dict(N=n,b=str(b),scale=str(scale),tangent=str(tangent),exterior=ex,exterior_floor=str(E),weighted=wei,beta=str(beta))
  print(z,float(E),wei['lower'],flush=True)
  Path('exterior.json').write_text(json.dumps(D,indent=2))
