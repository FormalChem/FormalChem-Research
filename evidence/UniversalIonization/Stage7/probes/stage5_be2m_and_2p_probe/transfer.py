from fractions import Fraction as Q
from math import factorial as fac, isqrt
from pathlib import Path
import numpy as np,json
def up(x):
 t=10**12
 return Q(isqrt((x.numerator*t*t)//x.denominator)+1,t)
def beta(i,j):return Q(fac(i)*fac(j),fac(i+j+1))
def cross():
 n=[1,2,2,2,2];p=[44,10,14,2,2];ell=[0,0,1,0,1]
 def operator(i,nuc=True):
  a,b,l=n[i],p[i],ell[i]
  # h_l=-1/288 d_t^2+l(l+1)/(288t²)-1/(3t)
  return [(c,i,j) for c,i,j in [(Q(l*(l+1)-a*(a-1),288),a-2,b),(Q(a*b,144),a-1,b-1),(Q(-b*(b-1),288),a,b-2),(Q(-int(nuc),3),a-1,b)] if c]
 def dot(A,B):
  return sum(c*d*beta(a+x,b+y) for c,a,b in A for d,x,y in B)
 S=np.array([[dot([(1,n[i],p[i])],[(1,n[j],p[j])]) if ell[i]==ell[j] else Q(0) for i in range(5)] for j in range(5)],object)
 U=np.array([[dot(operator(i),operator(j)) if ell[i]==ell[j] else Q(0) for i in range(5)] for j in range(5)],object)
 K=np.array([[2*dot(operator(i,False),[(1,n[j],p[j])]) if ell[i]==ell[j] else Q(0) for i in range(5)] for j in range(5)],object)
 T=np.eye(5,dtype=int).astype(object)*Q(1)
 for i in range(5):
  for j in range(i):T[i]-=T[j]*((T[i]@S@T[j])/(T[j]@S@T[j]))
 def bound(A):
  return max(sum((v@A@v)/(v@S@v) for v,l in zip(T,ell) if l==k) for k in [0,1])
 h2=bound(U);grad=bound(K);B=6*up(h2)+30*up(grad)
 return h2,grad,B
if __name__=='__main__':
 h2,grad,B=cross()
 finite=Q(json.load(open('sdp.json'))['rigorous_lower'])
 D=dict(h_squared_trace_bound=str(h2),gradient_squared_trace_bound=str(grad),off_diagonal_norm_upper=str(B))
 for k,f,key in [('R12','bounds','6_0'),('all_space','extended','72')]:
  L=Q(json.load(open(f+'.json'))[key]['lower'])
  J=(L+finite-up((L-finite)**2+4*B**2))/2
  val=max(L,J)
  D[k]=dict(QHQ_lower=str(L),coupled_two_by_two_lower=str(J),coupled_Ha=float(J),combined_lower=str(val),combined_Ha=float(val),finite_to_continuum_loss=str(finite-val),loss_Ha=float(finite-val),SDP_increment=str(val-L))
  print(k,float(B),float(J),float(val))
 Path('transfer.json').write_text(json.dumps(D,indent=2))
