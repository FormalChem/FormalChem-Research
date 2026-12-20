from bound import *
from laplace import solve
def tail(coef,r0):
 notes=[];data=[tuple(map(A,c)) for c in coef]
 for j in range(10):
  r=r0*2**j
  lvl=Q(0)
  for i in range(48):
   a=A(Q(r*(48+i),48));b=A(Q(r*(49+i),48))
   v=-4/a
   for x,c,d,e,f in data:
    y=x*a*a;z=x*b*b
    # rigorous rectangle for t exp(-t) terms, t in [y,z]
    v+=(c*(-y).exp() if c<0 else c*(-z).exp())
    v+=(d*z*(-y).exp() if d<0 else d*y*(-z).exp())
    v+=(e+f*z)*(-2*y).exp()
   lvl=min(lvl,lower(v))
  notes.append([r,str(lvl)])
 r=Q(r0*2**10)
 v=-4/r
 for x,a,b,c,d in coef:
  y=x*r*r;e=upper((-A(y)).exp())
  v+=min(0,a)*e-abs(b)*(y+1)*e-(abs(c)+abs(d)*(y+1))*e*e
 notes.append([int(r),str(v)])
 return min(Q(s) for _,s in notes),notes
def run(z):
 end=48
 co,loss,const,ev,L=choose(z,6,0,end,1)
 edge,notes=tail(co,end)
 print('edge',float(edge),flush=True)
 sub=144
 mesh=cells(co,sub,end,Q(0));rows=[];values=[]
 for l,j in [(0,0),(0,1),(0,2),(1,0)]:
  t=min(Q(F(edge*10**6),10**6),Q(round(ev[l][j]*10**5),10**5)-Q(1,2000))
  step=Q(1,5000)
  while (idx:=sturm(mesh,loss,l,t,True))>j:t-=step;step*=2
  lo=t;hi=min(t+step,Q(F(edge*10**6),10**6))
  while hi-lo>Q(1,10000):
   mid=(lo+hi)/2
   c=sturm(mesh,loss,l,mid,True)
   if c<=j:lo,idx=mid,c
   else:hi=mid
  rows.append([l,j,str(lo),idx])
  values.extend([lo]*(2 if not l and j<2 else 6))
 E=sum(sorted(values)[:6])-const
 print('full',float(E),rows,flush=True)
 return dict(n=6,box=end,tail_intervals=notes,subdivisions=sub,loss=str(loss),constant=str(const),lambda_list=list(map(str,L)),sturm=rows,lower=str(E),Ha=float(E),z=z)
if __name__=='__main__':
 D={}
 D['72']=run(json.load(open('laplace.json'))['bulk']['z'])
 Path('extended.json').write_text(json.dumps(D,indent=2))
 z,_=solve(6,sz=3300,M=144,box=56)
 D['144']=run(z.tolist())
 Path('extended.json').write_text(json.dumps(D,indent=2))
