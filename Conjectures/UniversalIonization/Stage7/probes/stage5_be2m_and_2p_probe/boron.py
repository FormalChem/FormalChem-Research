from fractions import Fraction as Q
from math import factorial as fac,ceil
from pathlib import Path
import json,sys
import numpy as np
from scipy.linalg import eigh
sys.path.insert(0,'../stage3_b8_p2')
import probe_b8_p2 as b8
from gmpy2 import mpq
def rad(l):
 n=l+1
 exps=list(map(Q,['.008','.018','.04','.08','.16','.32','.64','1.28','2.56','5.12','10.24','20.48']))
 def entry(a,b):
  def M(j):return fac(2*n+j)/(a+b)**(2*n+j+1)
  def T(k):return ((n*n+l*(l+1))*M(k-2)-n*(a+b)*M(k-1)+a*b*M(k))/2
  return M(0),T(2)-M(0)/2,T(0)-5*M(-1)
 return np.array([[entry(a,b) for a in exps] for b in exps],object).transpose(2,0,1)
def line(beta):
 vals=[];cert=[]
 for l in range(2):
  S,A,B=rad(l)
  d=np.array(S.diagonal(),float)**(-.5);dd=np.outer(d,d)
  _,U=eigh(np.array(A+beta*B,float)*dd,np.array(S,float)*dd)
  V=[]
  for j in range(1 if l else 2):
   a=U[:,j]*d
   v=np.array([Q(round(x*10**16)) for x in a],object)
   cert.append([str(t) for t in v])
   for w in V:v-=w*((w@S@v)/(w@S@w))
   V.append(v)
   c=(v@A@v)/(v@S@v);s=(v@B@v)/(v@S@v)
   vals.extend([(c,s,l,j)]*(2+4*l))
 vals.extend([(Q(-3,8),Q(0),-1,-1)]*8)
 best=sorted(vals,key=lambda v:v[0]+beta*v[1])[:8]
 return (Q(ceil(sum(q[0] for q in best)*10**8),10**8),Q(ceil(sum(q[1] for q in best)*10**8),10**8),dict(occupations=[q[2:] for q in best],raw_columns=cert))
def gap(a,upper):
 # Two opposite-spin s orbitals exterior to b; remaining electrons escape to infinity.
 # With t=2 alpha (r-b) the distribution is t^2 exp(-t)/2.
 def value(alpha,b,deg=8):
  moments=[Q(fac(2+i),2) for i in range(2*deg+2)]
  M=np.array([[b*moments[i+j]+moments[i+j+1]/(2*alpha) for i in range(deg+1)] for j in range(deg+1)],object)
  y=np.array(moments[:deg+1],object)
  v=np.linalg.solve(np.array(M,float),np.array(y,float))
  q=np.array([Q(round(s*10**19),10**19) for s in v],object)
  bound=(q@y)**2/(q@M@q)
  return alpha**2-9*bound,[str(t) for t in q]
 cases=[]
 for i in range(ceil(100*a)):
  l=Q(i,100);r=l+Q(1,100)
  (E,vec),al=min((value(alpha,r),alpha) for alpha in map(Q,['2','2.5','3','3.5','4','4.5']))
  gap=E-upper
  assert 2*gap*(a-l)**2<=1
  cases.append([str(l),str(r),str(al),vec,str(gap),str(2*gap*(a-l)**2)])
 return cases
def prove():
 upper=Q('-24.576')
 a=Q('.23')
 cases=gap(a,upper)
 print("max moment",float(max(Q(t[-1]) for t in cases)))
 # Finite set of upper affine supports of the weighted orbital sum.
 lines=[line(Q(i,20)) for i in range(1,16)]
 dual=json.load(open('dual.json'))
 d=Q(dual['7']['gamma_upper'])-4;d0=Q('2459411/500000')-5
 pair=b8.p2_coulomb_constant()[0];rate=Q(32)
 out=[]
 for name,x0,x1,slope,offset in [('small',0,a/4,d,0),('zero',a/4,None,d0,0),('pinned',a/4,None,d,-(5+d)*a)]:
  linear=rate*slope+pair/rate
  best=[]
  # sqrt(beta) intervals of width 1/100, plus [1,infinity)
  for j in range(101):
   lo=max(x0,Q(j,100));hi=Q(j+1,100) if j<100 else None
   if x1 is not None:hi=min(hi,x1) if hi is not None else x1
   if hi is not None and lo>=hi:continue
   options=[]
   for i,(A,B,_) in enumerate(lines):
    v=B-upper
    if hi is None and v>=0:continue
    pts=[lo]+([hi] if hi is not None else [])
    if v<0 and lo<=-linear/(2*v) and (hi is None or -linear/(2*v)<=hi):pts.append(-linear/(2*v))
    mx=max(A+v*t*t+linear*t+offset for t in pts)
    options.append((mx,i))
   mx,i=min(options);best.append([str(lo),str(hi),i,str(mx)])
  maximum=max(Q(t[-1]) for t in best)
  print(name,float(maximum),flush=True)
  out.append(dict(name=name,maximum=str(maximum),cases=best))
 return dict(a=str(a),upper=str(upper),gap_cases=cases,upper_affine_lines=[[str(x),str(y),occ] for x,y,occ in lines],pair=str(pair),rate=str(rate),branches=out)
if __name__=='__main__':
 res=prove()
 Path('boron.json').write_text(json.dumps(res,indent=2))
