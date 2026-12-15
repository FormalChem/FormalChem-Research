"""Offset verification in symmetric radial coordinates, independent grid and Legendre recurrence."""
from local import *
from scipy.special import eval_legendre
from fractions import Fraction as Q
from math import comb
from diagnose import diagnose
def offsets(rec,n,h):
    f,N,L,J,pri=[rec[k] for k in ('case','N','L','J','pri')]
    r,m,a,_=nodes(f,N,n)
    i,j=np.triu_indices(n)
    from opt import profile
    a0=profile(f,N,np.zeros(1))[0]
    b=a/a0
    mu=a*sum(comb(pri,l)*b**l*(1-b)**(pri-l)*val for l,val in enumerate(rec['mu']))
    ref=m@mu/(m@a)
    V=np.column_stack([eval_legendre(l,2*b-1)*np.sqrt(a) for l in range(J)])
    stack=np.stack([V@H for H in rec['H']])
    T=stack@stack.transpose(0,2,1)
    z,w=roots_legendre(h)
    for sl in np.array_split(np.arange(len(i)),max(1,len(i)//256)):
        l,k=i[sl],j[sl]
        x,y=r[l,None],r[k,None]
        d=y+x*z
        c=(x*x+y*y-d*d)/(2*x*y)
        F=np.polynomial.legendre.legval(c,T[:,l,k,None],tensor=False)
        rem=np.maximum(1+d*(2*F-(mu[l]+mu[k])[:,None]),0)
        ref+=(m[l]*m[k]*(1+(k!=l))/(4*r[k]))@(rem@w)/(m@a)
    return ref
def affine():
    old=exact_cloud()
    R=Q(3,4);m=Q(151,150)
    tail=252/R**2*sum((-1)**j*comb(2,j)*((1-R)**(8+j)/((7+j)*(8+j))) for j in range(3))
    mean=1/R-Q(3,10)/R**2
    D=Q(old['D_total'])
    upper=D-m*(m-1)*mean+m*tail
    cube=Q(355,113)*upper**3/Q(old['pi_I_cube_lower'])
    slack=Q(old['pi_PS_cube'])-Q(355,113)*cube
    return dict(scope='all_contractions',profile=old['profile'],masses=old['masses'],radii=old['radii'],distance=old['distance'],
        formula='R=3/4, u(r)=(R-r)/R^2 on core, mu=max(0,u) on core and zero elsewhere, F=0. 1/(r+s)-u(r)-u(s)=(r+s-R)^2/(R^2*(r+s)).',
        proof='Bound k*q by k*rho*rho off core^2. On core^2 charge sym(u) against q using nonnegative part and row <= rho, and charge nonnegative k-sym(u) against rho*rho. D-m(m-1)E[u]+m E[u_-].',
        D=str(D),E_u=str(mean),E_negative_part=str(tail),numerator_upper=str(upper),pi_I_cube_lower=old['pi_I_cube_lower'],
        ratio_cube_upper=str(cube),ratio_upper_float=float(cube)**(1/3),strict_upper='1092011/1000000',
        strict_upper_check=cube<Q(1092011,1000000)**3,pi_scaled_slack=str(slack),below_PS=slack>0,stage4_exact_QG=old['prices']['QG'])
def wider(f,N):
    return json.loads((ROOT/('angular8.json' if N==8 else 'angular64wide.json')).read_text()) if f=='p0' else json.loads((ROOT/(f+str(N)+'.json')).read_text())['angular']
if __name__=='__main__':
    out=[]
    print(affine(),flush=True)
    for f,N in CASES:
        rec=wider(f,N)
        diag=diagnose(f,N)
        val=[dict(n=n,h=h,C=offsets(rec,n,h)) for n,h in [(128,158),(240,224)]]
        print(f,N,val,flush=True)
        out.append(dict(case=f,N=N,diagnosis=diag,independent=val))
    (ROOT/'independent.json').write_text(json.dumps(out,allow_nan=False))
