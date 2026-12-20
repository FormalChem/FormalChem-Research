"""Continuous reduction in proof.py with a corrected scalar and a single exchange column.

The mu term must be MINIMIZED: min_mu (mu²/2 + 2 mu <g,u+v>) = -2<g,u+v>².
lambda is still a free multiplier for <g,f>=0. theta is free, see column().
Apply the real argument separately to real and imaginary parts. After eliminating
the cell duals u,v by maximization the variables are nodes, lambda, theta, mu.
For fixed nodes and lambda,theta the minimizer mu of this maximum also minimizes
the original form with u,v frozen at their optimal values there: differentiation
in u,v gives zero and the original mu coefficient is positive. Thus a lower
matrix with min_mu >=0 suffices. No choice of u,v may depend on a final test mu.

For the rounded lower matrix, minimize mu first (positive diagonal). At zero
nodes its lambda,theta block is strictly negative even before minimizing mu.
Hence inertia with exactly two negative directions implies a positive nodal
Schur complement after maximizing lambda,theta. Determine inertia in the
cheaper order, nodes from left to right followed by the three borders.
The off-radial problem has no borders. All finite checks use integer floors.
"""
import numpy as np
from flint import arb,ctx
from radial_cert import B,Q,Z,ORBITAL,b,t,expint,moment
from compress_trial import M2,M4,DELTA,SIGMA,EPS,ALPHA2
from compress_kernel import bench

SCALE=10**20
C=Q(7,10)
KEX=Q(24,10000)
DEG=6


def grid(n,m):
    return ([Q(6*i*i,n*n) for i in range(n)]
            +[6+Q(7*i*(i+m),m*m) for i in range(m+1)])


def orbital(xs,n):
    norm=sum(c*d*Q(2)/(a+z)**3 for a,c in zip(Z,ORBITAL) for z,d in zip(Z,ORBITAL))
    r2=sum(c*d*Q(24)/(a+z)**5 for a,c in zip(Z,ORBITAL) for z,d in zip(Z,ORBITAL))/norm
    assert ORBITAL[1]+ORBITAL[2]>0 and ORBITAL[4]+ORBITAL[5]>0
    tail2=sum(c*d*expint(a+z,Q(6),2) for a,c in zip(Z,ORBITAL)
              for z,d in zip(Z,ORBITAL))/B(norm)
    # Midpoint of p-weighted mass, as in radial_cert.py. On the first
    # cell use Lipschitz. The distance Hessian norm averages to <= 2/l.
    step=max([xs[1]]+[(r-l)**2/(4*l) for l,r in zip(xs[1:n],xs[2:n+1])])
    # x=max(r,s), y=min(r,s). Expand the logarithm in y/(5+x).
    # D_b = x/(1+bx)+sum_{j>=1} y^(2j)*b^(2j-2)/(x*(1+bx)^(2j+1)*(2j+1)).
    # x/(1+x/5)^3 <= 20/27. Bound the omitted tail by a geometric series.
    ratio=Q(36,121)
    rem=Q(20,27)*ratio**DEG/((2*DEG+3)*(1-ratio))
    error=B(2*step+rem)+2*(5-B(t))*tail2.sqrt()
    assert error<B(KEX) and (B(t*t+2*r2/3).sqrt()+error)<B(C)
    # So C I - K is positive for the compressed exchange kernel K.
    hi,lo=[],[]
    for l,r in zip(xs[:n],xs[1:]):
        w,wx=[sum(d*moment(a,l,r,j) for d,a in zip(ORBITAL,Z)) for j in (1,2)]
        x=wx/w
        assert w>0 and B(l)<x<B(r)
        weight=w/B(norm*(r-l)).sqrt()
        hi.append([weight*(B(t)-x/(1+B(b)*x))]+[
            -weight*B(b**(2*j-2))/(x*(1+B(b)*x)**(2*j+1)*(2*j+1))
            for j in range(1,DEG+1)])
        lo.append([weight*x**(2*j) for j in range(DEG+1)])
    return hi,lo,error


def dot(x,y):
    return sum(i*j for i,j in zip(x,y))


def column(hi,lo,seed):
    # For z=(C I-K)a, (C I-K)[v] >= 2 theta <z,v> - theta²<a,z>.
    # Only one column is needed. Two cumulative sums give K a in O(n).
    a=list(map(B,seed))
    right=[dot(row,a) for row in zip(*hi)]
    left=[arb(0)]*len(right)
    z=[]
    for u,v,w in zip(hi,lo,a):
        left=[x+y*w for x,y in zip(left,v)]
        right=[x-y*w for x,y in zip(right,u)]
        z.append(B(C)*w-B(ALPHA2)*(dot(u,left)+dot(v,right)))
    cost=dot(z,a)
    assert cost>0
    return z,cost


def zero(d):
    return [[arb(0) for _ in range(d)] for _ in range(d)]


def cell(l,r,first,radial,z=0,dense=False):
    # Order: u,v,left,right[,lambda,theta,mu]. g=sqrt(108)*r*exp(-3r).
    d=7 if radial else 4
    W=zero(d)
    def add(i,j,val):
        W[i][j]+=val
        if i!=j:W[j][i]+=val
    h=r-l
    x=(l+r)/2
    root=B(h).sqrt()
    c=2*b-DELTA
    if not radial and l:c-=1/r**2
    sup=3/l+c if l else c+27/h
    assert 9>2*h*h*sup
    tau=B(2*h*h/(9-2*h*h*sup))
    def mass(j):
        if j==-1:return (B(r)/B(l)).log()
        if j==-2:return B(1/l-1/r)
        return B((r**(j+1)-l**(j+1))/(j+1))
    def G(j):return arb(108).sqrt()*moment(Q(3),l,r,j+1)
    sr=B(x*x+M2).sqrt()
    mean=min(sr/(1+B(b)*sr),B(x/(1+b*x)+M2/(3*x*(1+b*x)**3)+b*b*M4/(5*x*(1+b*x)**4)))
    mean+=B(h*h/(12*l)) if l else B(h)
    k=penalty(radial,l,r)
    add(0,0,-tau-mean)
    add(1,1,-tau-mean-B(k))
    add(0,1,-tau)
    if radial:
        if r<=6 and not dense:
            add(1,1,-B(C))
            add(1,5,z)
        add(4,4,-tau*108*moment(Q(6),l,r,2))
        for j in (0,1):
            add(6,j,G(0)/root)
            add(4,j,-tau*G(0)/root)
    hats=[(2,[r/h,-1/h]),(3,[-l/h,1/h])][int(first):]
    for i,a in hats:
        for k,f in enumerate(a):
            if not f:continue
            u=B(f)*(mass(k)+tau*(B(c)*mass(k)+3*mass(k-1)))
            for col in (0,1):add(i,col,u/root)
            if radial:add(i,4,B(f)*(G(k)+tau*(B(c)*G(k)+3*G(k-1))))
        for j,y in hats:
            if j<i:continue
            add(i,j,B(a[1]*y[1]*h/2))
            for k,w in enumerate((a[0]*y[0],a[1]*y[0]+a[0]*y[1],a[1]*y[1])):
                if not w:continue
                integral=B(c)*mass(k)+3*mass(k-1)
                sq=B(c*c)*mass(k)+B(6*c)*mass(k-1)+9*mass(k-2)
                add(i,j,-B(w)*(integral+tau*sq))
    return W


def penalty(radial,l,r):
    if not radial:return Q(225,1000)
    # Young's inequality with rho=3/125 on the two weighted factors in core().
    rho=Q(3,125)
    return SIGMA+KEX+EPS*(rho*min(180,Q(43,10)+Q(11,4)*r*r)+1/rho/(1+l)**4)


def propose(xs,hi,lo):
    # Floating point, proposal only. No dense object participates in replay.
    n=len(xs)-1
    W=np.zeros((3*n+2,3*n+2))
    W[-1,-1]=.5
    for i,(l,r) in enumerate(zip(xs,xs[1:])):
        m=cell(l,r,i==0,True,dense=True)
        ix=[n+i,2*n+i,i-1,i,3*n,3*n+1]
        W[np.ix_(ix,ix)]+=np.array([[float(m[a][b]) for b in (0,1,2,3,4,6)]
                                   for a in (0,1,2,3,4,6)])
    K=np.tril(np.array(hi,float)@np.array(lo,float).T)
    u=slice(2*n,2*n+len(hi))
    W[u,u]-=float(ALPHA2)*(K+np.tril(K,-1).T)
    T=np.linalg.solve(-W[n:,n:],W[n:,:n])
    F=W[:n,:n]+W[:n,n:]@T
    h=np.diff(np.array(xs,float))
    scale=np.sqrt((h+np.r_[h[1:],0])/2)
    _,V=np.linalg.eigh((F+F.T)/2/scale[:,None]/scale[None,:])
    a=(T@(V[:,0]/scale))[n:n+len(hi)]
    if a[np.argmax(abs(a))]<0:a=-a
    return [Q(int(round(x*10**7)),10**7) for x in a]


def assemble(radial,n,m,seed=None):
    ctx.prec=192
    expint.cache_clear()
    xs=grid(n,m)
    count=n+m
    d=count+3*int(radial)
    A={}
    def add(i,j,x):
        if 0<=i<=j:A[i,j]=A.get((i,j),arb(0))+x
    # At r>20 take u=v=b f. Include both square-completion multipliers.
    tail=DELTA-Q(3,20)-b*b*penalty(radial,Q(20),Q(20))
    assert tail>0 and 2*108*expint(Q(6),Q(20),2)<B(tail)*B('1e-30')
    info={}
    if radial:
        hi,lo,error=orbital(xs,n)
        if seed is None:seed=propose(xs,hi,lo)
        assert len(seed)==n
        z,cost=column(hi,lo,seed)
        add(count,count,-B('1e-30'))
        add(count+1,count+1,-cost)
        add(count+2,count+2,B('1/2')-B('1e-30'))
        info.update(column_seed=seed,exchange_enclosure=str(error),column_cost=str(cost))
    for i,(l,r) in enumerate(zip(xs,xs[1:])):
        w=cell(l,r,i==0,radial,z[i] if radial and i<n else 0)
        ix=[i-1,i,*range(count,d)]
        # Exact local concave optimization of u,v, enclosed by Arb.
        for k in range(2):
            assert w[k][k]<0
            for j in range(k+1,len(w)):
                for q in range(j,len(w)):
                    w[j][q]-=w[k][j]*w[k][q]/w[k][k]
        for j,J in enumerate(ix):
            for q,K in enumerate(ix):
                if j<=q:add(J,K,w[j+2][q+2])
    # w[k][j] is accessed only above the diagonal. Subtract 2d scaled
    # units on all diagonals for a certified Loewner lower bound.
    M={}
    for key,v in A.items():
        a=int((v*SCALE).mid().floor().unique_fmpz())
        assert abs(v*SCALE-a)<2
        M[key]=a-2*d*int(key[0]==key[1])
    rows=[[M[i,i],M.get((i,i+1),0) if i+1<count else 0,
           *(M[i,j] for j in range(count,d))] for i in range(count)]
    border=[M[i,j] for i in range(count,d) for j in range(i,d)]
    return dict(radial=radial,core_cells=n,outer_cells=m,nodes=count,
                dimension=d,slots=len(M),scale=SCALE,rows=rows,border=border,**info)


def schur(cert):
    # Each scalar elimination rounds the exact Schur complement downward.
    # There are at most four active neighbors. Subtract four units from
    # each changed diagonal to dominate the four entry errors in its row.
    rows=cert['rows']
    B=cert['border']
    neg=0
    carry=0
    radial=cert['radial']
    cross=[0]*3 if radial else []
    pivots=[]
    if radial:
        a,h,_,d,_,f=B
        assert a<0 and a*d-h*h>0 and f>0
    for row in rows:
        p=row[0]+carry
        assert p
        pivots.append(p)
        neg+=int(p<0)
        q=row[1]
        u=[x+y for x,y in zip(row[2:],cross)]
        carry=(-q*q)//p-4
        cross=[(-x*q)//p for x in u]
        if radial:
            B=[x+(-u[i]*u[j])//p-4*int(i==j)
               for x,(i,j) in zip(B,((0,0),(0,1),(0,2),(1,1),(1,2),(2,2)))]
    assert neg==2*int(radial)
    if radial:
        a,h,c,d,e,f=B
        assert a>0 and a*d-h*h>0 and a*d*f+2*h*c*e-a*e*e-d*c*c-f*h*h>0
    return dict(negative_pivots=neg,min_abs_pivot=min(map(abs,pivots)),final_border=B)


RADIAL_KERNEL=r"""prelude
import Init
set_option maxRecDepth 32000
set_option maxHeartbeats 30000000

structure Row where
  d : Int
  q : Int
  l : Int
  t : Int
  m : Int

structure Border where
  a : Int
  h : Int
  c : Int
  d : Int
  e : Int
  f : Int

def ok (b : Border) : Bool :=
  b.a > 0 && b.a*b.d > b.h*b.h &&
  b.a*b.d*b.f + 2*b.h*b.c*b.e > b.a*b.e*b.e + b.d*b.c*b.c + b.f*b.h*b.h

def down (p x y : Int) : Int :=
  if p < 0 then x*y / (-p) else (-(x*y)) / p

def step (b : Border) (p x y z : Int) : Border :=
  ⟨b.a + down p x x - 4, b.h + down p x y, b.c + down p x z,
   b.d + down p y y - 4, b.e + down p y z, b.f + down p z z - 4⟩

def walk (b : Border) (d l t m : Int) (neg : Nat) : List Row → Bool
  | [] => neg = 2 && ok b
  | r::rs =>
    let p := r.d+d
    let x := r.l+l
    let y := r.t+t
    let z := r.m+m
    p != 0 && walk (step b p x y z) (down p r.q r.q - 4)
      (down p x r.q) (down p y r.q) (down p z r.q)
      (neg + if p < 0 then 1 else 0) rs

def validate (b : Border) (rows : List Row) : Bool :=
  b.a < 0 && b.a*b.d > b.h*b.h && b.f > 0 && walk b 0 0 0 0 0 rows

def tri (d : Int) : List (Int × Int) → Bool
  | [] => true
  | (a,q)::rs =>
    let p := a+d
    p > 0 && tri (down p q q - 4) rs

"""


def kernel_source(cert):
    radial=cert['radial']
    def literal(row):
        return '⟨'+','.join(map(str,row))+'⟩'
    theorems='radial_inertia' if radial else 'nonradial_positive'
    typ='Row' if radial else '(Int × Int)'
    data=',\n'.join(map(literal,cert['rows']))
    expr='validate '+literal(cert['border']) if radial else 'tri 0'
    return (RADIAL_KERNEL+f'def rows : List {typ} := [\n{data}]\n'
            +f'theorem {theorems} : {expr} rows = true := by decide +kernel\n'
            +f'#print axioms {theorems}\n')
