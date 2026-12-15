"""Scaled Li5 Riccati certificates and a compact angular-fibre obstruction."""
from fractions import Fraction as F
from functools import cache
from math import factorial
from itertools import product
import sys

from flint import arb, ctx
from atom import PROBES, hy
import weighted
sys.path.insert(0,str(PROBES/'stage6_li5_uncond_probe'))
import seams

# r_Li = 4 r_Be / 3. Both the derivative term and beta*Z/r
# are unchanged in the normalized radial quadratic form.
beta = F(45,32)
problem = seams.rad.PROBLEM
knots = [F(3,4)*x for x in problem.knots]
screen = problem.field


def enclose(v):
    return [F(str(t)) for t in hy.enclosure(v,14)]


def ball(q):
    return arb(str(q))


def radial_upper():
    # Trial u=r^(ell+1) sum c_i exp(-a_i r). Trace in the two-dimensional s
    # space plus one p trial, all doubled for spin. Even giving the radial
    # part ALL angular kinetic (theta=0) cannot exceed this upper bound.
    ctx.prec = 192
    A = [F(1,4),F(1,2),F(1),F(2),F(4),F(8)]
    coeffs = [[-166160,-133957,-23282791,-184646881,-946604478,-213853241],
              [-8932040,-36813050,-82782362,249446209,274333955,45159033],
              [504484,7066450,61050158,107857097,-71669219,108587866]]

    @cache
    def integral(n,x,r=F(0)):
        # Integral of r^n exp(-x r) from the specified endpoint to infinity.
        return (ball(factorial(n)/x**(n+1))*ball(-r*x).exp()*
                ball(sum((r*x)**k/factorial(k) for k in range(n+1))))

    @cache
    def entry(l,a,b):
        n,x = l+1,a+b
        def moment(k):
            return integral(k+2*n,x)
        def kinetic(offset):
            return (n*n*moment(offset-2)-ball(n*x)*moment(offset-1)
                    +ball(a*b)*moment(offset))
        S = moment(0)
        H = (ball(beta)*kinetic(0)+kinetic(2)-S)/2-4*ball(beta)*moment(-1)
        H += l*(ball(beta)*moment(-2)+S)
        def hinge(r):
            return integral(2*n+1,x,r)-ball(r)*integral(2*n,x,r)
        H += ball(screen[0])*S
        for r,s,u,v in zip(knots,knots[1:],screen,screen[1:]):
            H += ball((v-u)/(s-r))*(hinge(r)-hinge(s))
        return S,H

    def evaluate(l,i,j):
        terms = [(entry(l,a,b),u*v) for (a,u),(b,v) in product(
            zip(A,coeffs[i]),zip(A,coeffs[j]))]
        return tuple(sum(row[k]*w for row,w in terms) for k in (0,1))
    s,h = evaluate(0,0,0)
    t,g = evaluate(0,1,1)
    u,f = evaluate(0,0,1)
    w,v = evaluate(1,2,2)
    det = s*t-u*u
    if not (s>0 and det>0 and w>0):
        raise ArithmeticError("radial trial rank")
    tr = (h*t+g*s-2*u*f)/det
    return dict(exponents=A,coefficients=coeffs,s_trace=enclose(tr),p=enclose(v/w),
                occupation_upper=enclose(2*(tr+v/w))[1])


def fibre_upper():
    # Core directions have dot -1/10, uniformly rotated as a rigid pair,
    # independent of the outer tetrahedron (north pole plus three equator
    # vertices 120 degrees apart) with uniformly permuted outer labels.
    # Haar averaging gives cross 1/s. In each angular Barta row the other
    # block has zero linear expectation and adds nonnegative square cost.
    # For the core, maximize 2K/10-(1-1/100)K². For a given outer row,
    # concavity and permutation symmetry allow a single coefficient K
    # on its three edges. The mean dot against the other three is -3/4,
    # mean squared tangential projection 3/4. Hence gain <=3/4 per unit
    # angular budget. This even allows independent rows and full angular
    # kinetic in BOTH parts. The relaxed Li5 tangential square is weaker.
    ctx.prec = 192
    a,s = F(1,3),F(9,2)
    inner = ball((beta+2*a*a)/a)/ball(F(11,5)).sqrt()
    cross = 8*(beta+a*a+s*s)/s
    outer = ball((beta+2*s*s)/s)*(3/arb(2).sqrt()+3/arb(3).sqrt())
    # Angular budget c_i <= theta (1+beta/r_i^2)/2.
    full = (1+beta/a**2)/99+F(3,2)*(1+beta/s**2)
    radial = -4*(2*a+4*s)-2*problem.screen(4*a/3)-4*problem.screen(4*s/3)
    plain = inner+outer+ball(cross+radial)
    # Make the obstruction positive-measure. The same angular law works
    # when radii differ within each group. All within-group dots are <=0,
    # so distances are bounded below by their values at the left endpoints.
    # Newton averaging on a cross pair gives 1/r_outer. The log-gradient
    # estimates above hold row by row for unequal angular budgets.
    da = ds = F(1,1000)
    b, t = a+da, s+ds
    def minimum(l,h):
        return min([problem.screen(4*l/3), problem.screen(4*h/3)] +
                   [v for k,v in zip(knots,screen) if l<k<h])
    rect = (ball((beta+2*b*b)/a)/ball(F(11,5)).sqrt()+
            ball((beta+2*t*t)/s)*(3/arb(2).sqrt()+3/arb(3).sqrt())+
            ball(8*(beta+b*b+t*t)/s-4*(2*a+4*s)-
                 2*minimum(a,b)-4*minimum(s,t)+full))
    return dict(radii=[a,a,s,s,s,s],pair_and_screen=enclose(plain),
                sorted_box=[[a,b]]*2+[[s,t]]*4,box_geometry_upper=enclose(rect)[1],
                full_barta_cap=full,geometry_upper_half=enclose(plain+ball(full/2))[1],
                geometry_upper_all=enclose(plain+ball(full))[1])


def quadratic_angular():
    # Stage 6 p=2 Gram, A_lij=(r_i+r_j)*sum_k a_kl v_ij^(2k).
    # Use the l=1 square in angular.py, leave the l=2 Gram nonnegative.
    # Here c_i=theta/2, A_1ii=2*C1*r_i. Thus, writing X=sum r_i,
    # t^2 C1 X <= 2 theta (1-t) suffices. Also sum 1/d >=45/X.
    row = weighted.gram()
    c = sum(F(a,row['den']) for k,l,a in row['coeffs'] if l==1)
    theta = F(1,2)
    bounds = []
    for X,t in [(20,F(3,10)),(60,F(19,100)),(6000,F(1,50))]:
        slack = 2*theta*(1-t)-c*X*t*t
        if slack<0:
            raise ArithmeticError("angular budget")
        bounds.append(dict(sum_r_cap=X,t=t,slack=slack,coefficient=F(row['gamma'])+c*t))
    return dict(theta=theta,base=row,dipole=c,rows=bounds,
                formula="On X=sum r_i <= cap, W6 >= coefficient*X + 45*beta/X. W6 includes theta/2 of each angular Dirichlet integral and the weighted pair potential, before the nuclear and screen terms.")


def comparison(U, gaps):
    # Replay the actually coarsened Lean knots with exact Bernstein arithmetic.
    levels = {k:seams.radial_lean(k) for k in ('S0','S1','S2','P0')}
    if not all(d['structure'] and d['bernstein_nonnegative'] and
               d['shifted_tail_nonnegative'] for d in levels.values()):
        raise ArithmeticError("Riccati replay")
    v = [F(row['tau']) for row in levels.values()]
    occ = 2*(v[0]+v[1]+min(v[2],v[3]))
    radial = radial_upper()
    fibre = fibre_upper()
    if any(fibre['sorted_box'][j][1]>=r['b'] for j,r in enumerate(gaps)):
        raise ArithmeticError("moments do not vanish")
    # Exterior three-particle inequality 15/13 from Li5Tail. Cross pairs
    # each pay r_outer-r_inner. Dropping nonnegative inner pairs, beta and
    # -screen gives (2/13)*sum_outer r - 7*sum_inner r, globally.
    # Reserve one unit of each moment for a finite analytic tail estimate.
    penalty = sum(7*r['b']+F(49,4)+1/(2*r['gap']) for r in gaps)
    required = beta*U-occ
    tail = 1000*F(2,13)-penalty
    return dict(beta=beta,theta=F(1,2),screen_knots=knots,screen_values=screen,
                angular_lower=quadratic_angular(),
                levels=levels,segments=sum(l['segments'] for l in levels.values()),
                occupation_lower=occ,required_geometry=required,
                moment_weights=[1,1,1],tail_start=1000,tail_geometry_lower=tail,
                tail_weighted_margin=tail-required,global_crude_weighted_lower=-penalty-required,
                radial_trials=radial,angular_witness=fibre,
                half_certified_floors_margin_at_most=fibre['geometry_upper_half']-required,
                any_split_box_margin_at_most=radial['occupation_upper']+
                    fibre['box_geometry_upper']-beta*U,
                any_split_margin_at_most=radial['occupation_upper']+
                    fibre['geometry_upper_all']-beta*U,
                scope="Fixed scaled Li5 screen and beta. Arbitrary nonnegative multipliers for these three moments, any angular split, linear-in-neighbor directions Barta fields. Upper bounds only on the separated certificate, not on the physical energy.")


if __name__=='__main__':
    print(radial_upper())
    print(fibre_upper())
