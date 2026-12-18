"""All positive integer radial powers and all nonnegative Legendre degrees."""
import json
from fractions import Fraction as Q
from pathlib import Path
from gmpy2 import mpz
def prove(n):
 d=json.load(open('dual.json'))[str(n)]
 support=[[Q(i) for i in row] for row in d['support']]
 T=10**12
 rows=[(int(u*80),int(w*80),int(t*T)) for u,w,t in support]
 assert all([Q(a,80),Q(b,80),Q(c,T)]==s for (a,b,c),s in zip(rows,support))
 assert sum(t for u,w,t in rows)==(n-1)*T
 R=sorted(set(u for u,w,t in rows))
 # k tail by |P_l|<=1, or u=1 throughout.
 if R==[80]:K=2
 else:
  K=200
  assert (n-1)*Q(max(R),80)**K<1
 # Laplace's integral for P_l gives sqrt(pi/(2*l*(1-t^2))) by sin(phi)>=2phi/pi.
 # At t=-1 use 1; t=1 contributes positively.
 endpoint=sum(m for u,w,m in support if w==0)
 delta=min(4*w*(1-w) for u,w,m in support if 0<w<1)
 L=2400 if n==13 else 500
 assert endpoint<1 and (n-1)**2*Q(355,113)<(1-endpoint)**2*2*L*delta
 last=[mpz(0)]*len(rows);current=[mpz(1)]*len(rows)
 den=mpz(T)
 exceptions=[]
 for l in range(L):
  group=[sum(m*p for (u,w,m),p in zip(rows,current) if u==r) for r in R]
  # In a group with negative coefficient, u^k<=u. Discard positive groups.
  if sum(r*min(m,0) for r,m in zip(R,group)) < -den*80:
   exceptions.append(l)
   for k in range(1,K):
    assert sum(r**k*m for r,m in zip(R,group))>=-den*80**k,(l,k)
  nxt=[]
  for (u,w,m),p,q in zip(rows,current,last):
   v=(2*l+1)*(2*w-80)*p-l*6400*q
   assert v%(l+1)==0
   nxt.append(v//(l+1))
  last,current=current,nxt;den*=80
 print(n,L,K,len(exceptions),flush=True)
 return dict(m=n,theta_endpoint_mass=str(endpoint),min_sin_squared=str(delta),L=L,K=K,grid_denominator=80,mass_denominator=T,explicit_power_check_degrees=exceptions,radial_tail='u=1' if R==[80] else str((n-1)*Q(max(R),80)**K),gamma_upper=d['gamma_upper'],dictionary='any finite subset k>=1, ell>=0 integers')
if __name__=='__main__':
 Path('unrestricted.json').write_text(json.dumps([prove(13),prove(7)],indent=2))
