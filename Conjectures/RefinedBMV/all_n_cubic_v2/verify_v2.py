"""Exact finite witnesses and infinite Taylor certificates for the scaling limits."""

from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import comb, factorial
from pathlib import Path

import boundary_limit as boundary
import interior_limit as interior
from explore_v2 import diagnostics


def exact_jets(n, a, b, shell):
    """Direct triangle enumeration, independent of the exploration's prefix sums."""
    terms = [(Q(i), Q(j), a**(3*i)*b**(3*j)) for i in range(n+1)
             for j in range(n+1-i) if not shell or min(i,j,n-i-j) == 0]
    r = Q(n,3)
    terms.append((r,r,-(3*n if shell else comb(n+2,2))*(a*b)**n))
    return lambda i,j: sum((-s)**i*(-t)**j*c for s,t,c in terms)


def diagonal_log(n, a, shell, reverse=False):
    d = exact_jets(n, Q(1) if reverse else a, a, shell)
    f = d(0,0)
    f1 = d(0,1) if reverse else d(1,0)+d(0,1)
    f2 = d(0,2) if reverse else d(2,0)+2*d(1,1)+d(0,2)
    return f, f1/(2*f), (f2*f-f1**2)/(2*f*f)


def exact_candidate(name, n, a, b, shell=False):
    d=exact_jets(n,a,b,shell)
    A, l_a, l_a_prime = diagonal_log(n,a,shell)
    B, l_b, l_b_prime = diagonal_log(n,b,shell)
    h=Q(n,2)
    y_shift=v_shift=h
    if name in ('diagonal_weight','reverse_weight'):
        reverse=name == 'reverse_weight'
        y_shift += diagonal_log(n,a/b,shell,reverse)[1]
        v_shift -= diagonal_log(n,a,shell,reverse)[1]
    if name == 'gap_weight':
        y_shift += (a/b)**3/(1-(a/b)**3)
        v_shift -= a**3/(1-a**3)

    def z(i):
        return (d(i+1,1)+d(i,2)+y_shift*(d(i+1,0)+d(i,1))
                +v_shift*(d(i,1)+y_shift*d(i,0)))

    S = (l_b+y_shift)*(l_a+l_b+v_shift)+l_b_prime
    S_prime = l_a_prime*(l_b+y_shift)
    if name == 'rho_decreasing':
        return A*B, S*z(1)-(l_a*S+S_prime)*z(0), Q(0)
    if name in ('raw_dx','normalized_dx') or name.startswith('dx_exp_'):
        shift = Q(0)
        if name == 'normalized_dx':
            shift = -l_a
        if name.startswith('dx_exp_'):
            shift = Q(n,int(name.split('_')[-1]))
        return A*B, z(1)+shift*z(0), -(S_prime+(l_a+shift)*S)
    return A*B, z(0), -S


WITNESSES = [
    ('raw_dx',1,Q(1,8),Q(1,2),False),
    ('normalized_dx',1,Q(1,8),Q(1,2),False),
    ('rho_decreasing',1,Q(1,8),Q(5,8),False),
    ('dx_exp_12',4,Q(2,5),Q(3,5),False),
    ('dx_exp_6',96,Q(15,16),Q(39,40),False),
    ('gap_weight',48,Q(17,20),Q(19,20),False),
    ('curvature',6,Q(1,4),Q(1,3),True),
    ('diagonal_weight',6,Q(9,20),Q(1,2),True),
    ('reverse_weight',6,Q(1,4),Q(1,3),True),
    ('gap_weight',6,Q(3,17),Q(3,16),True),
]


def verify_witnesses():
    for name,n,a,b,shell in WITNESSES:
        q,u,v = exact_candidate(name,n,a,b,shell)
        ref_q, cases = diagnostics(n,a,b,shell=shell)
        assert (q,u,v) == (ref_q,*cases[name])
        assert q > 0
        if v == 0:
            assert u < 0
            print(f'{name:18} n={n:<2} roots={a},{b} shell={shell} sign exact {u}')
        else:
            if v > 0:
                assert u < 0 and u*u > q*v*v
                relative = float((q*v*v-u*u)/(q*v*v))
            else:
                assert u > 0 and u*u < q*v*v
                relative = float((u*u-q*v*v)/(q*v*v))
            print(f'{name:18} n={n:<2} roots={a},{b} shell={shell} relative squared gap {relative:.10g}')


def transform_limit_checks():
    def derivatives(x):
        # U=x^2 f, direct closed form and two derivatives in x.
        e1 = (-x).exp()
        e2 = (-2*x/3).exp()
        return (2-2*(1+x)*e1-x*x*e2,
                2*x*e1+(-2*x+2*x*x/3)*e2,
                (2-2*x)*e1+(-2+8*x/3-4*x*x/9)*e2)

    with localcontext() as ctx:
        ctx.prec = 115
        poly = interior.squared_numerator()
        two = Decimal(2)
        for beta,delta in [(1,1),(2,5),(10,1),(1,12),('0.07','0.09'),('0.2','3.6')]:
            b,s = Decimal(beta),Decimal(delta)
            a = b+s
            ua, da, _ = derivatives(a)
            ub, db, ddb = derivatives(b)
            va,vb = a*da-2*ua,b*db-2*ub
            la,lb = va/(2*a*ua),vb/(2*b*ub)
            lbp = (b*b*ddb-4*b*db+6*ub)/(2*b*b*ub)-2*lb*lb
            # d=2(L(b)-L(a))/(a-b)-exp(-(a+b)/3).
            def L(x):
                e=(-x).exp()
                return (1-e)/x, ((x+1)*e-1)/(x*x), (2-(x*x+2*x+2)*e)/(x**3)
            L_a,L_ap,L_app=L(a)
            L_b,L_bp,L_bpp=L(b)
            central=(-(a+b)/3).exp()
            D=2*(L_b-L_a)/s-central
            D_y=2*L_bp/s+2*(L_b-L_a)/s**2+central/3
            D_v=2*(L_bp-L_ap)/s+2*central/3
            D_yv=2*L_bpp/s+2*(L_bp-L_ap)/s**2-2*central/9
            Z=D_yv+(D_y+D_v)/2+D/4
            S=(la+lb+Decimal('0.5'))*(lb+Decimal('0.5'))+lbp
            expected=1296*a**4*b**6*s**4*ua*ub**3*(Z*Z-ua*ub*S*S/(a*b)**2)
            result=sum(c*((m*b+n*s)/3).exp()*b**i*s**j for (m,n,i,j),c in poly.items())
            assert expected > 0 and Z > 0
            assert abs((result-expected)/expected) < two**(-200)
        print('Interior polynomial agrees with six independent 115-digit derivative evaluations')


def verify_boundary_limit():
    p=boundary.certificate_polynomial()
    terms=boundary.derivative_terms(p,16)
    leading=max(terms)
    assert leading == (61,6,52488)
    assert all(e*(501-leading[1])<=leading[0]*(501-d) for e,d,c in terms if c<0)
    negatives=-sum(boundary.term_at_order(term,500) for term in terms if term[2]<0)
    lead=boundary.term_at_order(leading,500)
    assert negatives < lead
    for k in range(500):
        value=sum(boundary.term_at_order(term,k) for term in terms)
        assert (value == 0 if k < 18 else value > 0)
    print('Boundary exact Taylor certificate: 500 initial coefficients, tail ratio', float(negatives/lead))


def gadd(z,w):
    return z[0]+w[0],z[1]+w[1]


def gscale(c,z):
    return c*z[0],c*z[1]


def gmul(z,w):
    return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]


def gnorm_one(z):
    return abs(z[0])+abs(z[1])


def gpowers(z,limit):
    answer=[(Q(1),Q(0))]
    for _ in range(limit):
        answer.append(gmul(answer[-1],z))
    return answer


def verify_root():
    polynomial=boundary.certificate_polynomial()
    z=(Q('8.3381023369158'),Q('0.6862021048316'))
    u=gscale(-Q(1,3),z)
    assert u[0]**2+u[1]**2 < 9
    tay=(Q(1),Q(0))
    term=tay
    for k in range(1,101):
        term=gscale(Q(1,k),gmul(term,u))
        tay=gadd(tay,term)
    # The Euclidean error uses exp(|u|)<27. Rounding adds at most 2/grid.
    grid=10**40
    rounded=tuple(Q((x*grid).__floor__(),grid) for x in tay)
    epsilon=27*Q(3**101,factorial(101))+Q(2,grid)
    assert gnorm_one(rounded)<2
    exp_powers=gpowers(rounded,13)
    z_powers=gpowers(z,max(d for _,d in polynomial))
    estimate=derivative=(Q(0),Q(0))
    error=derivative_error=second_bound=Q(0)
    assert sum(Q(8,3)**k/factorial(k) for k in range(10))>14
    radius=Q(1,10**8)
    assert z[0]-radius>8 and z[0]**2+z[1]**2 < (9-radius)**2
    for (k,d),c in polynomial.items():
        j=13-k
        lam=Q(j,3)
        value=z_powers[d]
        dpower = gscale(d,z_powers[d-1]) if d else (Q(0),Q(0))
        dvalue=gadd(dpower,gscale(-lam,value))
        estimate=gadd(estimate,gscale(c,gmul(value,exp_powers[j])))
        derivative=gadd(derivative,gscale(c,gmul(dvalue,exp_powers[j])))
        power_error=j*2**max(j-1,0)*epsilon
        error+=abs(c)*9**d*power_error
        derivative_error+=abs(c)*(d*Q(9)**(d-1)+lam*9**d)*power_error
        second_bound+=abs(c)*(d*(d-1)*Q(9)**(d-2)+2*lam*d*Q(9)**(d-1)+lam**2*9**d)/14**j
    assert gnorm_one(estimate)+error<Q(1,10000)
    assert abs(derivative[0])-derivative_error>80000
    assert second_bound<320000000
    assert Q(1,10000*80000)<radius/2 and second_bound*radius/80000<Q(1,2)
    print('Boundary complex zero: exact contraction disk center 8.3381023369158 + 0.6862021048316 i, radius 1e-8')


def det3(matrix):
    return sum(matrix[0][i]*(matrix[1][(i+1)%3]*matrix[2][(i+2)%3]
                            -matrix[1][(i+2)%3]*matrix[2][(i+1)%3]) for i in range(3))


def multiply(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(len(a))) for j in range(len(a))]
            for i in range(len(a))]


def verify_trace():
    A=[[1,20,210],[20,402,4240],[210,4240,44903]]
    B=[[36501,-3820,190],[-3820,401,-20],[190,-20,1]]
    for matrix in (A,B):
        assert matrix[0][0]>0 and matrix[0][0]*matrix[1][1]-matrix[0][1]**2>0 and det3(matrix)>0
    word=B
    for letter in (A,B,A,A,B):
        word=multiply(word,letter)
    trace=sum(word[i][i] for i in range(3))
    assert trace<0
    print('Hillar–Johnson individual word, exact PD trace',trace)

    n,t=9,1000
    u=Q(1,t)
    epsilon=u*u/8
    q=u*u/(32*(n+1))
    r=q*(1-u)
    eta=u*u/(16*(n+1))
    B=[[1+epsilon,-1,q],[-1,1+epsilon,r],[q,r,eta]]
    assert (q*q+r*r)/epsilon < eta
    values=(0,1,t)

    def shell(a,b,c):
        return sum(a**i*b**j*c**(n-i-j) for i in range(n+1) for j in range(n+1-i)
                   if min(i,j,n-i-j)==0)-3*n*(a*b*c)**(n//3)

    result=sum(shell(values[i],values[j],values[k])*B[i][j]*B[j][k]*B[k][i]
               for i,j,k in product(range(3),repeat=3))
    assert result==Q(-299513364026188175572929294724079397,16384000000000000000000000000000)
    print('Shell trace n=9 at A=diag(0,1,1000), exact PD comparison defect',result)
    for n in (1,3,100):
        k=lambda a,b,c: sum(a**i*b**j*c**(n-i-j) for i in range(n+1) for j in range(n+1-i))
        defect=sum(k(i,j,l)*(-1 if i+j+l==1 else 0) for i,j,l in product(range(2),repeat=3))
        assert defect == -3
    print('Hermitian B=[[−1,1],[1,0]] with A=diag(0,1) gives exact unnormalized defect −3')


def verify_finite_boundary():
    source=Path(__file__).resolve().parents[1]/'all_n_cubic'/'boundary_coefficients.py'
    spec=spec_from_file_location('existing_boundary_coefficients',source)
    existing=module_from_spec(spec)
    spec.loader.exec_module(existing)
    for n,shift in [(129,1),(130,1),(150,1),(180,4),(240,4),(300,4)]:
        root=1 if n%3==0 else 3
        coeff=existing.boundary_coefficients(n,root)
        scaled=existing.packed_product(coeff,existing.binomial_poly(shift*n,shift*n))
        assert scaled and all(x>=0 for x in scaled) and any(x>0 for x in scaled)
        print(f'Finite zero-center boundary n={n}, T^{shift*n} reweighting, {len(scaled)} exact coefficients')


def high_precision_candidates():
    with localcontext() as ctx:
        ctx.prec=85
        counts=defaultdict(int)
        for n in (1,2,3,6,12,24,48,96,192,300,1000):
            for y in map(Decimal,('0.0001','0.1','1','5','30')):
                for gap in map(Decimal,('0.0001','0.1','1','10','50')):
                    a=(-(y+gap)/(3*n)).exp()
                    b=(-y/(3*n)).exp()
                    q, values=diagnostics(n,a,b)
                    for name in ('diagonal_weight','reverse_weight','dx_exp_3','dx_exp_2'):
                        u,v=values[name]
                        value=u+v*q.sqrt()
                        counts[name]+=value<0
        print('85-digit exploratory point counts (275 each), negative:',dict(counts))


if __name__=='__main__':
    verify_witnesses()
    verify_trace()
    verify_boundary_limit()
    verify_root()
    transform_limit_checks()
    interior.verify_interior()
    verify_finite_boundary()
    high_precision_candidates()
    for n,start in [(129,8.15+1.12j),(300,8.26+0.90j)]:
        w,v,step = boundary.finite_zero(n,start)
        print(f'Numerical finite zero n={n}: w={w}, v={v}, final Newton step={step:.3g}')
    print('PASS: exact certificates and selected high-precision checks')
