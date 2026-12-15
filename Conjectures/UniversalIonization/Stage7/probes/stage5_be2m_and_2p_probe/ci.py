from sto import *
from pyscf import fci
from itertools import combinations
from math import prod,sqrt
from functools import lru_cache

def cartesian(data,extra=True):
 norms,h,(R,A,B),C=data
 labels=[(0,0),(1,0)]+([(3,0)] if extra else [])+[(r,a) for r in ([2,4] if extra else [2]) for a in [1,2,3]]
 n=len(labels);z=Q(0);H=np.full((n,n),z);G=np.full((n,)*4,z)
 for i,(a,x) in enumerate(labels):
  for j,(b,y) in enumerate(labels):
   if x==y:H[i,j]=h[a,b]
   for k,(c,v) in enumerate(labels):
    for l,(d,w) in enumerate(labels):
     if x==y and v==w:G[i,j,k,l]=R[a,b,c,d]
     if x*y*v*w:
      factor=3*((x==v and y==w)+(x==w and y==v))-2*(x==y and v==w)
      if factor:G[i,j,k,l]+=factor*B[a,b,c,d]/25
     if (not x*y and x+y and not v*w and x+y==v+w):
      G[i,j,k,l]=A[a,b,c,d]/3
 return np.array([norms[a] for a,_ in labels]),H,G,labels

def normalized(M,H,G):
 d=1/np.sqrt(np.array(M,float))
 return np.array(H,float)*np.outer(d,d),np.array(G,float)*np.einsum('i,j,k,l->ijkl',d,d,d,d)
def replay(S,H,V,coeff):
 n=len(S)
 def one(i,j):return H[i%n,j%n] if i//n==j//n else 0
 def pair(i,j,k,l):return V[i%n,k%n,j%n,l%n] if i//n==k//n and j//n==l//n else 0
 def sign(D,A):return (-1)**sum(D.index(a)-i for i,a in enumerate(A))
 def wt(D):return prod(S[i%n] for i in D)
 den=sum(c*c*wt(d) for d,c in coeff.items())
 num=Q(0)
 for d,c in coeff.items():
  for e,t in coeff.items():
   if d>e:continue
   a=sorted(set(d)-set(e));b=sorted(set(e)-set(d))
   if len(a)>2:continue
   common=sorted(set(d)&set(e))
   v=Q(0)
   for m in [1,2]:
    if len(a)>m:continue
    for extra in combinations(common,m-len(a)):
     I=sorted(a+list(extra));J=sorted(b+list(extra))
     integr=one(*I,*J) if m==1 else pair(*I,*J)-pair(*I,*J[::-1])
     if integr:v+=sign(d,I)*sign(e,J)*integr*wt(set(common)-set(extra))
   num+=c*t*v*(1 if d==e else 2)
 return num/den
def main():
 D=json.load(open('sto.json'));out={}
 for key in ['10','4','5','6','7','8','9','Be_det']:
  z=int(key) if key!='Be_det' else 4
  x=list(map(Q,D[key]['params']))
  S,H,G,L=cartesian(radial(z,x,True,True))
  h,g=normalized(S,H,G)
  occ=[0,1]+list(range(3,3+min(3,z-4)))
  beta=[0,1]+list(range(3,3+max(0,z-7)))
  n=len(h)
  d=tuple(occ+[n+i for i in beta]);coef={d:Q(1)}
  if key=='4':
   for i in range(3,6):coef[(0,i,n,n+i)]=x[-1]*S[1]/S[i]
  E=replay(S,H,G,coef)
  assert E==Q(D[key]['energy'])
  vec=np.zeros((comb(n,len(occ)),comb(n,len(beta))))
  for det,c in coef.items():
   ids=[fci.cistring.str2addr(n,len(o),sum(1<<i for i in o)) for o in [[i for i in det if i<n],[i-n for i in det if i>=n]]]
   vec[tuple(ids)]=float(c)*sqrt(float(prod(S[i%n] for i in det)))
  vec/=np.linalg.norm(vec)
  val=fci.direct_spin1.energy(h,g,vec,n,(len(occ),len(beta)))
  assert abs(float(E)-val)<1e-8
  out[key]=dict(pyscf_energy=float(val),raw_STO_coefficients=[[list(k),str(v)] for k,v in coef.items()])
  if key=='4':
   e,ci=fci.direct_spin1.kernel(h,g,n,(2,2),tol=1e-12,max_cycle=120)
   dets=fci.cistring.make_strings(range(n),2)
   terms={}
   for i,j in zip(*np.where(abs(ci)>1e-6)):
    det=tuple(a+n*spin for spin,id in enumerate([i,j]) for a in range(n) if int(dets[id])&(1<<a))
    terms[det]=ci[i,j]/sqrt(float(prod(S[i%n] for i in det)))
   scale=max(map(abs,terms.values()))
   rat={det:Q(round(v/scale*10**14),10**14) for det,v in terms.items()}
   exact=replay(S,H,G,rat)
   print('Be CI',e,len(rat),float(exact),flush=True)
   assert abs(float(exact)-e)<1e-7
   out['compact_Be']=dict(pyscf_eigenvalue=float(e),energy=str(exact),Ha=float(exact),determinant_count=len(rat),raw_STO_coefficients=[[list(k),str(v)] for k,v in rat.items()])
  print(key,val,flush=True)
  Path('ci.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':main()
