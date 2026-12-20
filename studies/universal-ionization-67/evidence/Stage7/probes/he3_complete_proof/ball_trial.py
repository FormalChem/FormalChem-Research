"""A correlated doublet S trial in (B_R)^3, with a continuum variance enclosure.
Two inner electrons form a singlet. The outer s orbital has disjoint support.
The exchange copies in the antisymmetrizer therefore have disjoint supports
also after applying H. All numbers except log(2), pi² are rational before
outward enclosure; scale factors in the Hylleraas Jacobian cancel.
"""
import json
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from pathlib import Path
from collections import defaultdict
from trial_proposal import monomial

HERE=Path(__file__).resolve().parent


def add(*polys):
    out=defaultdict(int)
    for p in polys:
        for key,c in p.items():
            out[key]+=c
    return {k:c for k,c in out.items() if c}


def prod(p,q):
    out=defaultdict(int)
    for (i,j,k),c in p.items():
        for (l,m,n),d in q.items():
            out[i+l,j+m,k+n]+=c*d
    return dict(out)


def diff(p,axis):
    out={}
    for powers,c in p.items():
        a=powers[axis]
        if a:
            key=list(powers)
            key[axis]-=1
            out[tuple(key)]=c*a
    return out


def term(p,c,i,j,k):
    return {(a+i,b+j,d+k):c*v for (a,b,d),v in p.items()}


def atan_bounds(n,count=64):
    s=sum(F((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(count))
    return s,s+F(1,(2*count+1)*n**(2*count+1))


def constants():
    a,b=atan_bounds(5),atan_bounds(239)
    pi0,pi1=16*a[0]-4*b[1],16*a[1]-4*b[0]
    ln=sum(F(2,(2*i+1)*3**(2*i+1)) for i in range(100))
    return ((ln,ln+F(9,4*201*3**201)),(pi0**2,pi1**2))


@lru_cache(None)
def angular(j,k):
    # s=r*t, u=r*v, 0<t<1, 1-t<v<1+t. Weight t^(j-1)*v^(k-1).
    if k:
        return sum(F(2*comb(k,i),k*(i+j)) for i in range(1,k+1,2)),0,0
    if not j:
        return 0,0,F(1,4)
    if j%2==0:
        return F(2,j)*sum(F(1,2*i+1) for i in range(j//2)),0,0
    return sum(F(1,i*j) for i in range(1,(j-1)//2+1)),F(2,j),0


def inner(p,q):
    raw=prod(p,q)
    co=[F(0)]*3
    for (i,j,k),c in raw.items():
        if c:
            assert i+j+k>0
            for index,v in enumerate(angular(j,k)):
                co[index]+=F(c,i+j+k)*v
    lo=hi=co[0]
    for f,(a,b) in zip(co[1:],constants()):
        lo+=min(f*a,f*b)
        hi+=max(f*a,f*b)
    return lo,hi


def core_trial(params):
    # Polynomial in the physical Hylleraas coordinates s,t,u. Convert each
    # homogeneous term to units of the support radius a. Normalization
    # cancels the common coefficient denominator.
    a,k=params["a"],params["k"]
    cusp=add(*(term(monomial(i,j,l),c*a**(i+j+l),0,0,0)
               for i,j,l,c in params["terms"]))
    base={(i,j,0):(-1)**(i+j)*comb(k,i)*comb(k,j) for i in range(k+1) for j in range(k+1)}
    p=prod(base,cusp)
    pr,ps,pu=[diff(p,i) for i in range(3)]
    pru,psu=diff(pr,2),diff(ps,2)
    jac=term(p,1,1,1,1)
    # H p = image/(2*a²*r*s*u). Facets at r,s=1 have value and slope zero.
    image=add(term(diff(pr,0),-1,1,1,1),term(diff(ps,1),-1,1,1,1),
              term(diff(pu,2),-2,1,1,1),term(pr,-2,0,1,1),term(ps,-2,1,0,1),
              term(pu,-4,1,1,0),term(pru,-1,2,1,0),term(pru,-1,0,1,2),
              term(pru,1,0,3,0),term(psu,-1,1,2,0),term(psu,-1,1,0,2),
              term(psu,1,3,0,0),term(p,2*a,1,1,0),term(p,-4*a,0,1,1),
              term(p,-4*a,1,0,1))
    norm=inner(jac,jac)
    form=inner(jac,image)
    assert norm[0]==norm[1]>0 and form[0]==form[1]
    mean=form[0]/(2*a*a*norm[0])
    h2=inner(image,image)
    var=[v/(4*a**4*norm[0])-mean**2 for v in h2]
    assert 0<=var[0]<=var[1]
    moment=inner(jac,add(term(jac,a*a,2,0,0),term(jac,a*a,0,2,0)))
    assert moment[0]==moment[1]
    # Short rational endpoints preserve the outward enclosure in JSON.
    scale=10**12
    var=[F((var[0]*scale).__floor__(),scale),F((var[1]*scale).__ceil__(),scale)]
    return mean,var,moment[0]/(2*norm[0])


def outer_trial(width):
    # Reduced radial function u(x)=x²(1-x)² on [0,1].
    p=[0,0,1,-2,1]
    first=[i*p[i] for i in range(1,len(p))]
    second=[i*first[i] for i in range(1,len(first))]
    def norm2(z):
        return sum(F(a*b,i+j+1) for i,a in enumerate(z) for j,b in enumerate(z))
    mu=norm2(first)/(2*norm2(p)*width**2)
    return mu,norm2(second)/(4*norm2(p)*width**4)-mu**2


def main():
    params=json.loads(HERE.joinpath("trial_coefficients.json").read_text())
    a,k=params["a"],params["k"]
    cm,cv,m2=core_trial(params)
    rows=[]
    for r in (25,50,100):
        b=r//2
        om,ov=outer_trial(r-b)
        # Average over outer angle of W vanishes on this disjoint support,
        # also in cross terms with (H_core+T_outer)Psi. The two product
        # energy variances add. The remaining term is <W²>.
        # Orthogonality of Legendre multipoles in the outer angle gives
        # <(1/d_i-1/r)^2> <= t_i²/[3*r^4*(1-a²/r²)]. Use
        # (v1+v2)^2<=2(v1²+v2²) and the exact trial one-electron moment.
        w2=4*m2/(3*b*b*(b*b-a*a))
        mean=cm+om
        # Restricted to fixed spin and magnetic components in 2S^e,
        # 1s² 2s is the unique bare lowest configuration (zero extension).
        # Next bare level >= 2 e1+e3; all states with <=1 1s are >= -3.
        # Cauchy gives Vee >= sqrt(3)/R > 17/(10 R).
        beta=-4-F(2,9)+F(17,10*r)
        assert beta<mean
        # Two trial valence s waves on (a,R), sin(n*pi*(r-a)/(R-a)),
        # n=1,2, form a two-dimensional core+electron singlet-core subspace.
        # The monopole vanishes throughout its compression. Min-max gives
        # E_1 <= cm+2*pi²/(R-a)². This tests even a hypothetically optimal
        # Temple separator. For a positive separator gap g, success requires
        # variance <= g*(mean-E2), where E2 >= Bazley's lower endpoint.
        max_gap=cm+2*F(22,7)**2/(r-a)**2-mean
        capacity=max(max_gap,0)*(mean+F("2.9037474"))
        assert cv[0]+ov>capacity
        # Independent two-vector Lehmann-Maehly pencil. Disjoint shell
        # supports also diagonalize both exact forms (no exchange overlap).
        # Numerators <H-beta> and denominators ||(H-beta)psi||² give
        # inverse Ritz values on the span of the shifted trial vectors.
        cut=(2*b+r)//3
        inverse=[]
        for left,right in [(b,cut),(cut,r)]:
            mm,vv=outer_trial(right-left)
            h=cm+mm-beta
            assert h>0
            extra=4*m2/(3*left**2*(left**2-a*a))
            inverse.append([h/(h*h+cv[1]+vv+extra),h/(h*h+cv[0]+vv)])
        rows.append(dict(radius=r, shell_start=b, mean=mean, variance_lower=cv[0]+ov,
                         variance_upper=cv[1]+ov+w2, beta_excited_lower=beta,
                         beta_minus_mean=beta-mean, separator_gap_upper=max_gap,
                         max_variance_compatible_with_threshold=capacity,
                         best_separator_still_insufficient=True, temple_applicable=False,
                         lehmann_shell_cut=cut,lehmann_inverse_ritz_intervals=inverse))
    out=dict(core_radius=a,core_exponent=k,coefficients="trial_coefficients.json",neutral_core_mean=cm,
             neutral_core_variance=cv,neutral_trial_one_electron_M2=m2,
             local_neutral_temple_lower=cm-cv[1]/(-F(35,16)-cm),trial="(1-r/a)^k_+ (1-s/a)^k_+ a degree-five Hylleraas polynomial times a disjoint shell orbital, fermion antisymmetrized.",
             rows=rows,lehmann_maehly="Two exact diagonal inverse Ritz pencils from disjoint shell trials at the independently certified first-excited lower shift in each row. Both eigenvalues are positive, so no negative Lehmann branch gives a ground-energy lower bound.")
    HERE.joinpath("ball_trial.json").write_text(json.dumps(out,indent=2,default=str)+"\n")
    for row in rows:
        print("R, Etrial, variance upper, excited floor",row["radius"],
              *(f"{float(row[key]):.8f}" for key in ["mean","variance_upper","beta_excited_lower"]))


if __name__=="__main__":
    main()
