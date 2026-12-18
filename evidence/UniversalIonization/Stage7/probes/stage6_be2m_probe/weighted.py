"""Weighted removal with an energy deficit variable d, exact pair minorant and radial inertia."""
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import minimize
from gmpy2 import mpq as Q
from flint import arb,ctx
BASE=Path(__file__).resolve().parent.parent
sys.path[:0]=[str(BASE/'stage5_be2m_and_2p_probe'),str(BASE/'be_dianion_breakthrough')]
import geometry as geo
import bound as bd

def fit(beta,delta,gamma,sz=900,box=16,M=46,start=None,p=2):
    r=box*np.arange(1,sz+1)/(sz+1)
    h=box/(sz+1)
    t=4*(np.arange(M+1)/M)**2
    a,b=t[:-1],t[1:]
    x=(a*a+a*b+b*b)/3
    w=2*(b-a)/np.sqrt(np.pi)
    s=r[:,None]**2*x; G=np.exp(-s); B=s*G**2
    K=(beta+(r-h/2)**p)/(2*beta*h**2)
    diag=K+(beta+(r+h/2)**p)/(2*beta*h**2)-4/r+((gamma-4)*r**(p-1)+delta*r**p-p*(p-1)*r**(p-2)/4)/beta
    def fun(z,full=False):
        m,u=z.reshape(2,-1)
        W=w*np.exp(-u)
        D=G*m-.5*G**2
        V=D@((1+u)*W)-B@W
        C=np.sum(.5*(1+u)*W*m*m)
        A=diag+V
        rows=[]
        for l in [0,1]:
            ev,vec=eigh_tridiagonal(A+l*(l+1)*(1/r**2+r**(p-2)/beta)/2,-K[1:],select='i',select_range=(0,2))
            for j in range(3):rows.extend([(ev[j],l,j,vec[:,j]**2)]*(4*l+2))
        occ=sorted(rows,key=lambda r:r[0])[:6]
        rho=sum(i[-1] for i in occ)
        value=sum(i[0] for i in occ)-C
        if full:return value+14.6301238199+delta,[(i[0],i[1],i[2]) for i in occ]
        dm=(rho@G-m)*(1+u)*W
        du=(rho@B-u*(rho@D-.5*m*m))*W
        return -value,-np.r_[dm,du]
    init=np.r_[2*np.exp(-.13*x)+4*np.exp(-6*x),.25*x]
    res=minimize(fun,init if start is None else start,jac=True,method='L-BFGS-B',bounds=[(0,6)]*M+[(0,22)]*M,
                 options={'maxiter':130,'ftol':1e-11,'maxcor':25})
    return res.x,fun(res.x,True)

gamma=Q(3328402,10**6)
def gram():
    c={(0,0):756244,(2,1):138416,(4,1):216118,(7,2):98284}
    proof=geo.certify(c)
    assert proof and min(c.values())>0 and 6*c[0,0]-sum(c.values())==geo.DEN*gamma
    return dict(den=geo.DEN,coeffs=[[*k,v] for k,v in c.items()],gamma=str(gamma),**proof)

def inertia(mesh,b,d,l,t,jensen):
    S=bd.S
    h=mesh[0][1]
    edge=(Q(1,2)-4*h-max(t+(Q(1,2)+(4-gamma)*h)/b,0)*h*h/2)/h
    assert edge>0 and min(mesh[0][2:])>=0
    diag=[bd.interval(S*edge)];off=[]
    for a,r,u,v in mesh[1:]:
        K=(1+a*a/b)/2
        m=(a+r)/2;h=r-a
        L=Q(l*(l+1),2)
        shift=(L-Q(1,2)-d*h*h/4+jensen*a*a/(2*(b+6*a*a)))/b-t
        def pot(x,w):
            return w-4/x+L/m**2*(1-2*(x-m)/m)+shift+((gamma-4)*x+d*x*x)/b
        left,right=pot(a,u),pot(r,v)
        if min(left,right)>=0 and max(left,right)*h*h>=K/2: left=right=Q(0)
        c=max(abs(left),abs(right))
        eps=max(Q(1,10**8),c*h*h/(8*K))
        assert c*(1+1/eps)*h*h<9*K
        left-=c*eps;right-=c*eps
        x,y=bd.interval(S*(K/h+h*(3*left+right)/12))
        diag[-1]=(diag[-1][0]+x,diag[-1][1]+y)
        diag.append(bd.interval(S*(K/h+h*(left+3*right)/12)))
        off.append(bd.interval(S*(h*(left+right)/12-K/h)))
    return bd.inertia(diag,off)

def certify(b,d,U,z=None,sub=256,M=48,jensen=True):
    ctx.prec=120
    if z is None:z,_=fit(float(b),float(d),float(gamma),sz=1400,box=14,M=M)
    z=[int(round(float(v)*10**6)) for v in z]
    co,loss,C,_,L=bd.choose(np.array(z)*1e-6,6,0,12,0)
    assert not loss and not any(L)
    end=16
    mesh=bd.cells(co,sub,end,Q(0))
    tail=-Q(4,end)+(d*end**2+(gamma-4)*end-Q(1,2))/b
    assert 2*d*end>4-gamma
    for x,a,f,c,h in co:
        assert a>=0 and f==0 and c<=0 and h<=0
        tail+=c+h/5
    r=np.arange(.002,end,.002);h=.002
    pot=-4/r+(float(d)*r*r+float(gamma-4)*r-.5+jensen*r*r/(2*(float(b)+6*r*r)))/float(b)
    for x,a,f,c,v in co:
        y=float(x)*r*r;g=np.exp(-y)
        pot+=float(a)*g+(float(c)+float(v)*y)*g*g
    K=(1+(r-h/2)**2/float(b))/(2*h*h)
    diag=pot+K+(1+(r+h/2)**2/float(b))/(2*h*h)
    rows=[];vals=[]
    for l,num in [(0,3),(1,1)]:
        ev=eigh_tridiagonal(diag+l*(l+1)*(1/r**2+1/float(b))/2,-K[1:],select='i',select_range=(0,num-1),eigvals_only=True)
        for j,e in enumerate(ev):
            # Proposal errors have no bearing on the final index or rational floor.
            t=Q(round(e*10000),10000)-Q(4,sub)
            step=Q(1,100)
            while (idx:=inertia(mesh,b,d,l,t,jensen))>j:
                t-=step;step*=2
            assert t<tail
            rows.append([l,j,str(t),idx]);vals.extend([t]*(2 if l==0 else 6))
    lower=sum(sorted(vals)[:6])-C-U+d
    print('weighted',float(b),float(d),float(lower*b),rows,flush=True)
    return dict(power=2,jensen=jensen,gram=gram(),beta=str(b),d=str(d),coefficients_micro=z,subdivisions=sub,tail_start=end,tail_floor=str(tail),sturm=rows,constant=str(C),
                weighted_residual=str(b*lower),margin_vs_E5=str(-d) if lower>0 else None)
