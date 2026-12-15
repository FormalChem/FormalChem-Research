from ci import cartesian,normalized,Q,fac,comb,prod,sqrt
import numpy as np,json
from scipy.sparse import coo_matrix
from pathlib import Path
from itertools import combinations,permutations,product
import cvxpy as cp
from pyscf import fci
from functools import lru_cache
from gmpy2 import isqrt
from time import monotonic
# u=t^n(1-t)^p, t=r/12, radial measure dt, angular measure dOmega/(4 pi)
def beta(i,j):
 return Q(fac(i)*fac(j),fac(i+j+1))
def tri(i,a,j,b):
 return sum(comb(i,k)*beta(k,a)*beta(j+i-k,a+b+k+1) for k in range(i+1))
def primitives():
 ns=[1,2,2,2,2];ps=[44,10,14,2,2];ls=[0,0,1,0,1]
 z=Q(0);S=np.full((5,5),z);H=S.copy()
 R=[np.full((5,)*4,z) for _ in range(3)]
 for i,j in product(range(5),repeat=2):
  a,b=ns[i]+ns[j],ps[i]+ps[j]
  if ls[i]==ls[j]:
   S[i,j]=beta(a,b)
   H[i,j]=((ns[i]*ns[j]+ls[i]*(ls[i]+1))*beta(a-2,b)-(ns[i]*ps[j]+ns[j]*ps[i])*beta(a-1,b-1)+ps[i]*ps[j]*beta(a,b-2))/288-beta(a-1,b)/3
  for k,l in product(range(5),repeat=2):
   c,d=ns[k]+ns[l],ps[k]+ps[l]
   for L in range(3):
    if not (abs(ls[i]-ls[j])<=L<=ls[i]+ls[j] and abs(ls[k]-ls[l])<=L<=ls[k]+ls[l] and (ls[i]+ls[j]+L)%2==0 and (ls[k]+ls[l]+L)%2==0):continue
    R[L][i,j,k,l]=(tri(a-1-L,b,c+L,d)+tri(c-1-L,d,a+L,b))/12
 T=np.eye(5,dtype=int).astype(object)*Q(1)
 for i in range(5):
  for j in range(i):T[i]-=T[j]*((T[i]@S@T[j])/(T[j]@S@T[j]))
 W=np.kron(T,T)
 return cartesian(((T@S@T.T).diagonal(),T@H@T.T,[(W@a.reshape(25,25)@W.T).reshape((5,)*4) for a in R],T))
def solve(standard=False):
 start=monotonic()
 S,H,V,labels=primitives()
 h,g=normalized(S,H,V)
 n=18;N=6
 pairs=list(combinations(range(n),2))
 maps=[]
 for perm,flip in product(permutations([1,2,3]),[0,1]):
  maps.append([2*labels.index((r,perm[a-1] if a else 0))+(s^flip) for r,a in labels for s in range(2)])
 def sector(a,b,ph=False):
  return ((a%2)+(-1 if ph else 1)*(b%2),(1<<labels[a//2][1])^(1<<labels[b//2][1]))
 variables={}
 @lru_cache(None)
 def idx(a,b,c,d):
  if a==b or c==d or sector(a,b)!=sector(c,d):return 0,0
  orbit={}
  for m in maps:
   i,j,k,l=m[a],m[b],m[c],m[d]
   s=1 if (i<j)==(k<l) else -1
   key=tuple(sorted((tuple(sorted([i,j])),tuple(sorted([k,l])))))
   if key in orbit and orbit[key]!=s:return 0,0
   orbit[key]=s
  key=min(orbit)
  return variables.setdefault(key,len(variables)+1),orbit[key]
 # sparse row, entry 0 is a constant
 @lru_cache(None)
 def gamma(a,b):
  return tuple(idx(a,j,b,j) for j in range(n) if j not in [a,b])
 def entry(name,a,b,c,d):
  if name=='G':
   k,v=idx(a,d,c,b)
   return [(k,-5*v)]+(list(gamma(a,c)) if b==d else [])
  k,v=idx(a,b,c,d)
  items=[(k,5*v)]
  if name=='Q':
   if a==c and b==d:items.append((0,5))
   for p,q,r,s,sign in [(a,c,b,d,-1),(b,d,a,c,-1),(a,d,b,c,1),(b,c,a,d,1)]:
    if p==q:items.extend((k,sign*v) for k,v in gamma(r,s))
  return items
 # Keep all symmetry blocks. The objective is formed in exact integer intervals.
 blocks=[]
 for name in 'DQG':
  ph=name=='G';group={}
  for a,b in (product(range(n),repeat=2) if ph else pairs):group.setdefault(sector(a,b,ph),[]).append((a,b))
  for lab,I in group.items():
   elements=[]
   for i,(a,b) in enumerate(I):
    for j,(c,d) in enumerate(I):
     elements.extend((i*len(I)+j,k,v) for k,v in entry(name,a,b,c,d) if v)
   blocks.append((name,lab,len(I),elements))
 nv=len(variables)
 print('variables',nv,'max PSD',max(t[2] for t in blocks),flush=True)
 scale=10**15
 def normalized_floor(num,den):
  q=(num*scale)**2/den
  s=int(isqrt(q.numerator//q.denominator))
  return s if num>=0 else -s-1
 coeff=[0]*(nv+1);trace=np.zeros(nv+1,dtype=int);err=0
 for a,b in pairs:
  k,v=idx(a,b,a,b);trace[k]+=v
  for c,d in pairs:
   k,v=idx(a,b,c,d)
   if not v:continue
   i,j,r,s=[x//2 for x in [a,b,c,d]]
   val=(V[i,r,j,s] if a%2==c%2 and b%2==d%2 else 0)-(V[i,s,j,r] if a%2==d%2 and b%2==c%2 else 0)
   if val:coeff[k]+=v*normalized_floor(val,S[i]*S[j]*S[r]*S[s]);err+=1
 for a,b in product(range(n),repeat=2):
  i,j=a//2,b//2
  if a%2==b%2 and H[i,j]:
   w=normalized_floor(H[i,j]/5,S[i]*S[j])
   for k,v in gamma(a,b):
    if v:coeff[k]+=v*w;err+=1
 assert len(variables)==nv and trace[0]==0 and coeff[0]==0
 x=cp.Variable(nv)
 conditions=[trace[1:]@x==15];matrices=[]
 for name,lab,l,e in blocks:
  i,j,v=zip(*e)
  mat=coo_matrix((v,(i,j)),shape=(l*l,nv+1)).tocsr()
  matrices.append(mat)
  conditions.append(cp.reshape(mat[:,1:]@x+mat[:,0].toarray().ravel(),(l,l),order='C')>>0)
 obj=np.array(coeff[1:],float)/scale
 model=cp.Problem(cp.Minimize(obj@x),conditions)
 val=model.solve(solver='CLARABEL',max_threads=2,max_iter=110,tol_gap_abs=1e-7 if standard else 1e-8,tol_feas=1e-8 if standard else 1e-9,tol_gap_rel=1e-8 if standard else 5e-10)
 print('Clarabel',model.status,val,monotonic()-start,flush=True)
 # Rebuild PSD dual witnesses as integer Gram products, bounding all errors by Tr D=15.
 unit=10**10; common=unit**2
 assert common%scale==0
 y=round(-conditions[0].dual_value*unit)
 deficit=[int(c)*(common//scale)-int(t)*y*unit for c,t in zip(coeff,trace)]
 gram=[]
 for con,M,(name,lab,l,_) in zip(conditions[1:],matrices,blocks):
  E,U=np.linalg.eigh(con.dual_value)
  factor=np.rint((U*np.sqrt(np.maximum(E,0)))*unit).astype(np.int64)
  gram.append(factor.tolist())
  Z=factor.astype(object)@factor.astype(object).T
  co=M.tocoo()
  for i,j,v in zip(co.row,co.col,co.data):deficit[j]-=int(v)*int(Z.flat[i])
 D=Q(15*int(y)*unit+deficit[0]-15*sum(abs(d) for d in deficit[1:]),common)-Q(15*err,scale)
 print('certified',float(D),flush=True)
 eci=fci.direct_spin1.kernel(h,g,9,(3,3),tol=1e-10,max_cycle=100)[0]
 assert float(D)<eci+1e-8
 out=dict(n=6,Z=4,R=12,radial_powers=[[1,44],[2,10],[2,14],[2,2],[2,2]],angular_labels=labels,variables=nv,psd_blocks=[(b[0],b[1],b[2]) for b in blocks],solver='CVXPY CLARABEL',status=model.status,iterations=model.solver_stats.num_iters,seconds=monotonic()-start,primal_numeric=val,PySCF_FCI=float(eci),rigorous_lower=str(D),lower_Ha=float(D),dual_trace_numerator=int(y),unit=unit,dual_deficit_l1=str(Q(sum(abs(d) for d in deficit[1:]),common)),integral_error=str(Q(15*err,scale)),gram_numerators=gram)
 Path('sdp_standard.json' if standard else 'sdp.json').write_text(json.dumps(out))
if __name__=='__main__':
 solve()
 solve(True)
