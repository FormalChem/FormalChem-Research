"""Power 3/2. t=2 sqrt(rs)/(r+s), w=(1+cos)/2."""
from weighted import bd,geo,ctx,Q,np,fit,eigh_tridiagonal
from gmpy2 import isqrt
def gram():
    c={(0,0):740050,(2,1):227722,(2,2):28253,(3,1):85640,(3,2):44683}
    poly={(k,j):sum(c.get((k,l),0)*geo.LEGENDRE[l][j] for l in range(j,3))
          for k in range(4) for j in range(3)}
    rem=geo.multiply({(0,0):-4,(2,1):4},geo.multiply(poly,poly))
    for i,a in enumerate([4,-4,1]):rem[i,0]=rem.get((i,0),0)+geo.DEN**2*a
    stack=[(geo.bernstein(rem),0)];leaves=depth=0
    while stack:
        rows,n=stack.pop()
        if all(min(row)>=0 for row in rows):
            leaves+=1;depth=max(depth,n)
        else:
            assert n<36
            if n%2:stack.extend((list(zip(*r)),n+1) for r in geo.bisect_rows(list(zip(*rows))))
            else:stack.extend((r,n+1) for r in geo.bisect_rows(rows))
    assert min(c.values())>=0
    return dict(den=geo.DEN,coeffs=[[*k,v] for k,v in c.items()],leaves=leaves,max_depth=depth,
                gamma=str(Q(6*c[0,0]-sum(c.values()),geo.DEN)))

def down(x):
    s=10**15
    return Q(isqrt(x.numerator*s*s//x.denominator),s)
def up(x):return down(x)+Q(1,10**15)

def inertia(mesh,b,D,G,l,t):
    S=bd.S;h=mesh[0][1]
    assert G>0 and D>0
    # |u(r)|^2 <= r ||u'||^2 on the first cell.
    edge=(Q(1,2)-4*h-(max(t,0)+G*up(h)/b)*h*h/2-h*up(h)/(8*b))/h
    assert edge>0 and min(mesh[0][2:])>=0
    diag=[bd.interval(S*edge)];off=[]
    for a,r,u,v in mesh[1:]:
        K=(1+a*down(a)/b)/2
        m=(a+r)/2;h=r-a
        L=Q(l*(l+1),2)
        # -G sqrt(x) and D x^(3/2) are convex. Use their tangents at m.
        # (L-3/16)/sqrt(x) uses its chord when negative, tangent otherwise.
        def pot(x,w):
            extra=-G*(x+m)/(2*down(m))+D*down(m)*(3*x-m)/2
            if L==0:extra-=Q(3,16)/down(x)
            else:extra+=(L-Q(3,16))*(3*m-x)/(2*m*up(m))
            return w-4/x+L/m**2*(1-2*(x-m)/m)-t+extra/b
        left,right=pot(a,u),pot(r,v)
        if min(left,right)>=0 and max(left,right)*h*h>=K/2:left=right=Q(0)
        c=max(abs(left),abs(right))
        eps=max(Q(1,10**8),c*h*h/(8*K))
        assert 3*a>=m and 3*m>=r and c*(1+1/eps)*h*h<9*K
        left-=c*eps;right-=c*eps
        x,y=bd.interval(S*(K/h+h*(3*left+right)/12))
        diag[-1]=(diag[-1][0]+x,diag[-1][1]+y)
        diag.append(bd.interval(S*(K/h+h*(left+3*right)/12)))
        off.append(bd.interval(S*(h*(left+right)/12-K/h)))
    return bd.inertia(diag,off)

def certify(b,d,U,lam=Q(3,100),sub=256,M=46,z=None):
    ctx.prec=120
    g=gram();D=d-3*lam*lam;G=4-Q(g['gamma'])-3*lam/4
    if z is None:
        z,_=fit(float(b),float(D),4-float(G),sz=1400,box=14,M=M,p=1.5)
        z=[int(round(float(v)*10**6)) for v in z]
    co,loss,C,_,L=bd.choose(np.array(z)*1e-6,6,0,12,0)
    assert not loss and not any(L)
    end=16
    mesh=bd.cells(co,sub,end,Q(0))
    tail=-Q(4,end)+(D*64-4*G-Q(3,64))/b
    assert 3*D*end>G
    for x,a,f,c,h in co:
        assert a>=0 and f==0 and c<=0 and h<=0
        tail+=c+h/5
    r=np.arange(.002,end,.002);h=.002
    pot=-4/r+(float(D)*r**1.5-float(G)*r**.5-3/16/r**.5)/float(b)
    for x,a,f,c,v in co:
        y=float(x)*r*r;g0=np.exp(-y)
        pot+=float(a)*g0+(float(c)+float(v)*y)*g0*g0
    K=(1+(r-h/2)**1.5/float(b))/(2*h*h)
    diag=pot+K+(1+(r+h/2)**1.5/float(b))/(2*h*h)
    rows=[];vals=[]
    for l,num in [(0,3),(1,1)]:
        ev=eigh_tridiagonal(diag+l*(l+1)*(1/r**2+1/(float(b)*np.sqrt(r)))/2,-K[1:],select='i',select_range=(0,num-1),eigvals_only=True)
        for j,e in enumerate(ev):
            t=Q(round(e*10000),10000)-Q(5,sub)
            step=Q(1,100)
            while (idx:=inertia(mesh,b,D,G,l,t))>j:
                t-=step;step*=2
            assert t<tail
            rows.append([l,j,str(t),idx]);vals.extend([t]*(2 if l==0 else 6))
    lower=sum(sorted(vals)[:6])-C-U+D
    print('power',float(b),float(d),float(lam),float(lower*b),rows,flush=True)
    return dict(power='3/2',beta=str(b),d=str(d),gram=g,lambda_gradF=str(lam),coefficients_micro=z,
        subdivisions=sub,tail_start=end,tail_floor=str(tail),sturm=rows,constant=str(C),weighted_residual=str(b*lower),
        margin_vs_E5=str(-d) if lower>0 else None)
if __name__=='__main__':
    print(gram())
    z=None
    for d in ['.13','.129','.128','.127']:
        out=certify(Q('.08'),Q(d),Q('-14.6301238199'),Q('.032'),sub=192,z=z)
        z=out['coefficients_micro']
