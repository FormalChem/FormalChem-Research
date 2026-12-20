"""Consequences of the literal RealHPSKinetic + RealHPSMeanField inputs.
No numerical root solver is trusted here. For a given N, the right side
is increasing in A and its smearing minimum is bracketed by rationals.
The lower bracket proves *compatibility with this scalar relaxation* only.
"""
from fractions import Fraction as F
from math import ceil
A2=F(184147,80000)
B2=F(89,60)
KIN=F(448753,125000)
BASE=F(94807,100000)
D=10**15

def root(x):
    x=F(x)
    i,j=0,D*(1+ceil(x))
    while j-i>1:
        m=(i+j)//2
        if m**3*x.denominator<=x.numerator*D**3: i=m
        else: j=m
    return F(i,D),F(j,D)

def minimizer(A):
    l,h=F(0),F(1,3)
    if 2*A2*A*h**3+B2*h*h<=1: return h,h
    for _ in range(60):
        m=(l+h)/2
        if 2*A2*A*m**3+B2*m*m<=1: l=m
        else: h=m
    return l,h

def gap(k,z,n):
    u,v=root(n)
    lo=z*(1+KIN/v**2)
    hi=z*(1+KIN/u**2)
    r,s=minimizer(lo)
    lower=lo*(1+A2*r*r)+1/s+B2*r-k*n
    r0=minimizer(hi)[1].limit_denominator(10**6)
    upper=hi*(1+A2*r0*r0)+1/r0+B2*r0-k*n
    if lower<=0<=upper: raise ArithmeticError("increase precision")
    return lower,upper,r0

def bound(k,z):
    # Lieb plus the witness for N>Z, N>=9.
    i,j=max(z,8),2*z+1
    if j<=i+1: return 2*z
    while j-i>1:
        m=(i+j)//2
        if gap(k,z,m)[1]<0: j=m
        else: i=m
    return i

def uniform(k,kinetic=KIN):
    # Suppose N >= Z/k + B Z^(1/3). For Z>=8 put x=Z^(-2/3) <=1/4.
    # (1+gx)^3 <= (1+kBx)^2, hence KIN*Z*N^(-2/3) <= d*Z^(1/3)/(1+gx).
    # Smear with r=c*Z^(-1/3), and use the last inequality to absorb b*c*x.
    c=F(4809,8000)
    g=F(5,2)
    d=kinetic*root(k*k)[1]
    value=(d+A2*c*c+1/c)/k
    B=F(ceil(value*10**6),10**6)
    if not (3*c<=2 and 2*k*B>=3*g and (k*B)**2>=3*g*g+g**3/4 and
            d*(g-A2*c*c)>=B2*c*(1+g/4) and B>=4 and k<1):
        raise ArithmeticError("all-charge inequality")
    # Z<8: N<=2Z by integrality, Z < 4 Z^(1/3). For N<=8 use the same
    # argument or N<=Z when Z>=8. As Z grows, the optimal scalar smearing
    # has c=(2a)^(-1/3) and yields the limit below.
    return dict(kappa=str(k),slope=str(1/k),slope_decimal=float(1/k),B=str(B),
                B_decimal=float(B),c=str(c),d_upper=str(d),g=str(g),
                absorption_slack=float(d*(g-A2*c*c)-B2*c*(1+g/4)),
                scalar_asymptotic_infimum_B=(float(kinetic)*float(k)**(2/3)+
                    3*float(A2)**(1/3)/2**(2/3))/float(k))

def integer_hps(z):
    a,b=root(z)
    lo=ceil(z/BASE+F(34,5)*a)-1
    hi=ceil(z/BASE+F(34,5)*b)-1
    if lo!=hi: raise ArithmeticError("integer enclosure")
    return lo

def run(k):
    t=[]
    for z in range(1,119):
        t.append([z,integer_hps(z),min(2*z,integer_hps(z)),bound(BASE,z),bound(k,z)])
    cases=[]
    for z in [14,73,74,118]:
        for kk in [BASE,k]:
            n=bound(kk,z)
            lo=gap(kk,z,n)[0]
            hi,r=gap(kk,z,n+1)[1:]
            if min(lo,-hi)<=0: raise ArithmeticError('wrong adjacent signs')
            cases.append(dict(Z=z,k=str(kk),upper=n,excluded=n+1,r=str(r),
                              exclusion_margin_lower=str(F(int(-hi*10**9),10**9)),
                              scalar_room_at_upper_lower=str(F(int(lo*10**9),10**9))))
    return dict(assumptions=dict(a=str(A2),b=str(B2),kinetic=str(KIN)),
                uniform=[uniform(BASE),uniform(k)],adjacent_signs=cases,
                integer_columns=['Z','published_HPS_only','min_Lieb_HPS',
                                 'optimized_published_inputs','optimized_new_inputs'],
                integer_curve=t,first_strict_gain_over_Lieb=next(v[0] for v in t if v[4]<2*v[0]),
                gains_over_published_plus_Lieb=sum(v[4]<v[2] for v in t),
                extra_integer_gains_from_kappa=[v[0] for v in t if v[4]<v[3]],
                scope='Optimal at each listed charge for these scalar inequalities, excluding unrelated element-specific theorems. No exact critical N inferred.',
                correction='RealAtomicStability.Z73 denotes exponent 7/3 and gives a lower energy bound for every positive integer Z.')

def virial(k,ball):
    """Use the same HPS removal exponent, no external analytic constants.
    Assume a cut RMS radius <=L. Summing the nuclear tangent gives A>=N/L
    per unit cut mass. Seek V >= N*q/L for Coulomb repulsion. Two choices:
    - Pair tangent in RealHPSKinetic with d=(10/7)L: q=c*N-e.
    - Smear points on spheres of radius N^(-1/3)L, compare with a ball of
      mass N and radius tL by positivity of the Coulomb form. Its potential
      dominates N*(3/(2tL)-r^2/(2(tL)^3)), its energy is 3N^2/(5tL).
      Subtract N^(4/3)/(2L) for self energies. The average squared radius
      gained by smearing is N^(-2/3)L^2. Thus q=c*N-e*N^(1/3).
    For lambda>=Z/2, virial plus hydrogenic filling yields
    (2lambda-Z)A+V <= 2*(11449/10000)*lambda^2*N^(1/3) for the full state.
    Both left terms dominate the corresponding cut terms. Pass to the
    mass-one limit, choosing L strictly below the resulting RMS lower bound.
    The ratio bound follows as in hps_moment_ratio_le. Send the relative
    cutoff loss and the slack in L to zero using hps_cutoff_with.
    With N>=Z/k+B Z^(1/3), q >= c*Z/k, lambda=(1-c/k)Z suffices.
    In the integer cases fix lambda at the first excluded n. q increases
    and N^(-2/3) decreases beyond n, so the same exclusion works above n.
    """
    t=F(129,100) if ball else F(10,7)
    c=(F(9,10) if ball else F(3,4))/t-1/(2*t**3)
    e=F(1,2)+1/(2*t**3) if ball else 3/(4*t)
    cost=F(7521,3200)*2*F(11449,10000)
    lam=1-c/k
    ans=uniform(k,cost*lam)
    if not (lam>=F(1,2) and c*F(ans['B'])>e*F(13,10) and F(13,10)**3>=2 and c>e/3):
        raise ArithmeticError('virial estimate')
    def one(z,n):
        u,v=root(n)
        q=c*n-e*(v if ball else 1)
        l=max(z-q,F(z,2)).limit_denominator(10000)
        if 2*l<z: l=F(z,2)
        A=z+cost*l*l/(2*l-z+q)/u**2
        r=minimizer(A)[1].limit_denominator(2000)
        margin=k*n-((1+A2*r*r)*A+1/r+B2*r)
        return dict(Z=z,exclude=n,lambda_H=str(l),r=str(r),
                    margin_floor=str(F(margin.numerator*10**8//margin.denominator,10**8)))
    rows=[]
    for z in range(1,119):
        i,j=max(z,8),2*z+1
        while j-i>1:
            m=(i+j)//2
            if F(one(z,m)['margin_floor'])>0: j=m
            else: i=m
        rows.append(one(z,j) if j<=2*z else dict(Z=z,exclude=2*z+1,method='Lieb'))
    return dict(method='spherical smearing vs uniform ball' if ball else 'pair tangent',
                t=str(t),c=str(c),e=str(e),lambda_all_over_Z=str(lam),
                kinetic_limit=str(cost*lam),uniform_limit=ans,witnesses=rows,
                strict_uniform_statement='Choose B slightly larger than B_decimal to handle the limiting weak inequality.',
                status='new virial derivation, constants checked, Lean not_run')
