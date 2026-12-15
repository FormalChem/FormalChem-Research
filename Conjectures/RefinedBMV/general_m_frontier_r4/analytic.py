"""Rational bounds for the top singleton and quantitative collision strips."""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product

def exp_gt(x,y):
    """Prove exp(x)>y from strictly nonnegative Taylor coefficients."""
    x,y=Q(x),Q(y)
    assert x>0
    term=total=Q(1)
    for k in range(1,256):
        if total>y: return
        term*=x/k
        total+=term
    raise ArithmeticError((x,y))

def outer():
    # N=n+1, q_j=1/[N(1-exp(-s_j/n))], K=N^3/binom(n+3,3).
    # Normalized model with u_j=N q_j, d_j=u_j-1.
    # Verify identities as POLYNOMIAL identities via interpolation on exact grid.
    # All have degree <=2 in N,d1,d2 once the powers of q and K are removed.
    for N,d1,d2 in product(map(Q,(2,3,4)),repeat=3):
        h=lambda d:(N-2*d)/(2*N)
        a=lambda d:(N*(N+1)-2*N*d+2*d*d)/(2*N*N)
        v0=(N-d1-d2)/N
        assert a(d1)-h(d1)**2==(N+2)/(4*N)
        assert v0-h(d1)-h(d2)==0
    # Relative errors after division by K*prod(q). Worst real part a=alpha-2.
    a=126
    assert Q(a,16)>=2
    assert (1+Q(4,a))**3<8 and 16<1+a
    for l in range(1,4):
        assert Q(7,8)>Q(l,4)
        assert Q(1,1+a)<Q(1,4)
    exp_gt(Q(a,4),16*(a+1)*128)
    assert (1-Q(2,a))/2-Q(1,128)>Q(1,4)
    assert Q(1,4)-8*Q(1,128)>=Q(1,8)
    assert (3+Q(1,128))/(1-Q(1,128))+1<8
    assert 1+2*(3+Q(1,128))/(1-Q(1,128))<12
    assert 2*12**2*16**2==73728
    exp_gt(Q(a,4),576*(a+1))
    # h3 at beta<=8 by Jensen, at 8..32 by retaining the tangent remainder
    # on [0,1/beta], and beyond 32 by the geometric mean bound.
    assert 80*3**8*6<2**22
    exp_gt(4,50)
    assert Q(1,3)-Q(1,10)>Q(1,5)
    assert Q(3,20*32**2*6)>Q(1,2**22)
    exp_gt(16,8*33**2)
    assert Q(2,33)<Q(1,2)
    assert (1-Q(4,32))/2-Q(1,8)>=Q(1,4)
    assert Q(4,2**22*8)>=Q(1,2**24)
    exp_gt(Q(3*a,4)-64,2**20*(a+1)**3)
    assert Q(1,4)>Q(3,a+1)
    # Sharper constants for the part not already in the global finite prefix.
    a=78
    assert Q(6*18**2,19*20)>5 and Q(1,18)+Q(1,80)<Q(1,14)
    assert (1+Q(4,a))**3<Q(5,4)
    assert all(5*16**l<=2*(1+a)**l for l in (1,2,3))
    exp_gt(Q(a,8),2)
    exp_gt(Q(a,4),64*(a+1))
    exp_gt(Q(a,4),18*(a+1))
    assert (1-Q(2,a))/2-Q(1,128)>Q(1,4)
    assert 80*3**8*6 < 2**14*14**2
    assert Q(3*14**2,20*32**2*6)>Q(1,2**14)
    assert Q(4,2**14*8)>=Q(1,2**16)
    exp_gt(Q(3*a,4)-40,Q(2**11*(a+1)**3,14))
    assert Q(1,4)>Q(3,a+1)
    return {'alpha_min':80,'beta_min':0,'beta_max':None,
            'orders':'all positive integers and the continuum',
            'geometric_proof_all_n_from_alpha':128,
            'sharpened_for_n_ge_17_from_alpha':80,
            'relative_error_l_for_n_ge_17':'(alpha-1)^l exp(-l*(alpha-2)/4)/2',
            'residual_bound_for_n_ge_17':'8*(alpha-1)^3 exp(-3*(alpha-2)/4) K*q1*q2*(q1*x+q2*y)*min(1,beta)^2',
            'reserve_bound_for_n_ge_17':'2^-8 exp(-alpha/2) K*q2*(q1*x+q2*y)*min(1,beta)'}


def binary():
    # Exact Taylor proof of M >= exp(-s) s^2 I/160 and W_22/2 >= exp(-s)s^2/80.
    for k in range(11):
        c=comb(k+3,3)
        a=Q(1,c)-Q(1,4)**k
        h=(Q(k+1,c)-Q(1,2)**k)/2
        b=Q(comb(k+2,2),c)-Q(3,4)**k
        if k<2: assert (a,b,h)==(0,0,0)
        else: assert a*b>h*h and min(a,b,h)>0
        if k==2: assert a==b==Q(3,80) and h==Q(1,40)
    assert Q(comb(13,3),4**10)<Q(1,4)
    assert Q(13,3)*Q(3,4)**10<Q(1,4)
    assert Q(9,16)>Q(1,2)
    assert Q(14,44)<1 and Q(3*14,4*13)<1

def strips():
    binary()
    # g(s) below bounds binary eigenvalues and h at the wall by 8g.
    assert Q(8,4096)<Q(1,160)
    assert Q(1,4096)<Q(1,80*3)
    # High-gap wall after congruence: determinant >=1/16, trace <=4.
    assert Q(1,64)>Q(8,2**14)
    assert Q(1,4)>Q(8,2**14)
    assert Q(1,6*80*3)>Q(1,2**14)
    # On complex disk radius 1 all normalized weights have modulus <=16.
    # Stepping distance <=r=g/128 perturbs a weight by <=16r<=g/8
    # (apply Schwarz to a difference, using |W(z)-W(0)|<=32 instead).
    assert Q(32,128)<=Q(1,4)
    assert Q(2*32,128)<1
    # On |z|<=r, |A|<=16^2/g+16, |L|<=2*16^2/g+16.
    assert (16**2+16)*128**2<2**23
    assert (2*16**2+16)*128<2**17
    assert 2**23+2**34<2**35
    return {'wall_gap_min':'1/1000','radius':'2^-36*g(s)^6',
            'g_compact':'2^(-12-2*ceil(s))*min(1,s^2)',
            'top_pair_g_for_s_ge_128':'2^-14',
            'bottom_pair_g':'g_compact; alpha>=128 also has the full outer theorem',
            'upper_pair':{'s':'beta','split':'alpha'},'lower_pair':{'s':'alpha','split':'beta'}}

def origin():
    r=Q(1,1000)
    tail=6*((1+3*r+r*r)/(1-r)-1)
    assert Q(1,40)-tail==Q(323,333000)>0
    return {'diameter_max':'1/500','centered_radius':str(r),'quadratic_margin':str(Q(1,40)-tail)}
