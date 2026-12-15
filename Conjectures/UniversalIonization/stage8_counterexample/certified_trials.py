"""Explicit continuum trial bounds. No finite-basis eigenvalue used as a lower bound."""
from itertools import product
from math import factorial
from pathlib import Path
import json
import re

import sympy as sp
from flint import ctx, arb, arb_mat, fmpq as Q, fmpq_mat

ctx.prec = 512
W4 = Path(""
          "attempts/Conjectures/W4_IonizationSublinear/lean/W4Ionization")


def interval(x, digits=28):
    scale = 10**digits
    return [int((x*scale).lower().floor().unique_fmpz()),
            int((x*scale).upper().ceil().unique_fmpz()), scale]


def two():
    # x,y,w > 0, r1=y+w, r2=x+w, u=r12=x+y. Common 16*pi^2 omitted.
    # Spin singlet with symmetric spatial combinations of correlated exponentials.
    x, y, w = sp.symbols("x y w")
    r, s, u = y+w, x+w, x+y
    polynomials = [r*s*u, (r+s)*u, r*s, s*(r*r+u*u-s*s), r*(s*s+u*u-r*r)]
    integrals = [[(i,j,k,int(c)*factorial(i)*factorial(j)*factorial(k))
                  for (i,j,k),c in sp.Poly(p,x,y,w).terms()] for p in polynomials]

    def entries(left, right):
        a,b,c = left
        d,e,f = right
        rates = (b+e+c+f, a+d+c+f, a+d+b+e)
        powers = [[(arb(100)/t)**(i+1) for i in range(4)] for t in rates]
        px, py, pw = powers
        norm, nuclear, pair, cross1, cross2 = [
            sum(co*px[i]*py[j]*pw[k] for i,j,k,co in terms) for terms in integrals]
        kinetic = ((a*d+b*e+2*c*f)*norm + ((a*f+c*d)*cross1+(b*f+c*e)*cross2)/2)/20000
        return norm, nuclear, kinetic+pair

    basis = sorted({(max(a,b), min(a,b), c) for a,b,c in
                    product([48, 72, 91, 118, 165, 270], [3, 8, 15, 27, 46, 75, 120],
                            [0, 11, 37, 105, 265])})
    n = len(basis)
    S, A, K = [arb_mat(n,n) for _ in range(3)]
    for i, left in enumerate(basis):
        for j, right in enumerate(basis[:i+1]):
            a,b,c = right
            for M, p, q in zip((S,A,K), entries(left,right), entries(left,(b,a,c))):
                M[i,j] = M[j,i] = p+q
    # One shifted inverse iteration series proposes a rational vector.
    z = arb(Q(91102823,10**8))
    def trial(z, shift):
        t = (K-A*z+S*shift).solve(S)
        v = arb_mat([[int(i==0)] for i in range(n)])
        for _ in range(5):
            v = t*v
            v = arb_mat([[v[i,0].mid()] for i in range(n)])
        scale = arb(10)**38/max(abs(v[i,0]) for i in range(n))
        coeff = [int((scale*v[i,0]).mid().floor().unique_fmpz()) for i in range(n)]
        v = arb_mat([[i] for i in coeff])
        mass, nuclear, const = [(v.transpose()*M*v)[0,0] for M in (S,A,K)]
        if not mass > 0:
            raise ArithmeticError("norm")
        return coeff, nuclear/mass, const/mass

    coeff, a, e = trial(z, z*z/2)
    h_coeff, h_a, h_e = trial(arb(1), arb(Q(527751,10**6)))
    h_energy = h_e-h_a
    if not h_energy < arb(Q(-52774,100000)):
        raise ArithmeticError("H- bound")
    root = a-(a*a-2*e).sqrt()
    z0 = Q(int((root*10**10).upper().ceil().unique_fmpz()), 10**10)
    bounds = []
    for charge in [z0,Q(999,1000),Q(1)]:
        upper = e-a*arb(charge)
        diff = upper+arb(charge)**2/2
        if not (diff < 0):
            raise ArithmeticError("two-electron binding")
        bounds.append(dict(Z=str(charge), E_trial_Ha=interval(upper),
                           E1_Ha=str(-charge**2/2), gap_Ha=interval(diff)))
    return dict(N=2, arb_bits=ctx.prec, certified_from=str(z0),
                spin="singlet", spatial="sum c_i (1+P12) exp(-(a*r1+b*r2+c*r12)/100)",
                perimetric="r1=y+w, r2=x+w, r12=x+y, x,y,w>0",
                weight="r1*r2*r12, common factor 32*pi^2 removed after symmetrization",
                terms=[[*p,v] for p,v in zip(basis,coeff)], H_minus_coefficients_same_basis=h_coeff,
                H_minus_Ha=interval(h_energy), crossing_trial=interval(root),
                certified=bounds, extension="scale all exponents by Z/Z0 for Z>=Z0, pair term grows linearly")


def four():
    # Read the precise STO geminals whose norm and Coulomb integrals are proved
    # in RealLiAnionCert. Replace H by <1/r> in its one-body contraction.
    text = (W4/"Unconditional/RealLiAnionCert.lean").read_text()
    def get(name):
        row = re.search(r"^def "+name+r" .*?:= (?:encode )?(.+)$", text, re.M)
        return json.loads(row[1])
    groups = get("basis")
    x,y = ([fmpq_mat(m) for m in get(name)] for name in ("X","Y"))
    def moment(i,j,k):
        power = i%11 + j%11 + k
        decay = Q(2+7*(i//11+j//11), 2)
        return factorial(power)/decay**(power+1)
    def blocks(k):
        return [fmpq_mat([[moment(i,j,k) for j in g] for i in g]) for g in groups]
    s, r = blocks(2), blocks(1)
    def sandwich(m,n):
        return [a*b*c for a,b,c in zip(m,s,n)]
    def tr(m,n):
        return sum((2*l+1)*sum(i*j for i,j in zip(a.entries(),b.entries()))
                   for l,(a,b) in enumerate(zip(m,n)))
    mass = attraction = Q(0)
    for (a,b),(c,d) in product(((x,y),(y,x)),repeat=2):
        ac = sandwich(a,c)
        norm = tr(sandwich(b,d),s)
        cycle = sandwich(sandwich(a,d),sandwich(b,c))
        mass += tr(ac,s)*norm-tr(cycle,s)
        attraction += 4*(tr(ac,r)*norm-tr(cycle,r))
    if not (mass > 0 and mass*get("D")**4 == get("massExact")):
        raise ArithmeticError("geminal normalization")
    A = attraction/mass
    T = Q(get("oneExact"),get("massExact"))+3*A
    B = Q(get("withinExact")+get("betweenExact"),get("massExact"))
    if not (T > 0 and B > 0 and T-3*A+B == Q(get("numeratorExact"),get("massExact"))):
        raise ArithmeticError("trial coefficients")
    # Maximize sqrt(-E) over dilations. Supremum of affine functions and 0
    # is convex, giving a chord upper bound for the THREE-electron norm.
    l2,l3 = Q(-1451869,500000), Q(-14991,2000)
    g2,g3 = (-arb(l2)).sqrt(), (-arb(l3)).sqrt()
    def f4(z):
        return (arb(A*z-B))/(2*arb(T).sqrt())
    def f3(z):
        return arb(3-z)*g2+arb(z-2)*g3
    d3,d2 = f4(3)-g3, f4(2)-g2
    root = 3-d3/(d3-d2)
    z0 = Q(int((root*10**9).upper().ceil().unique_fmpz()),10**9)
    values = []
    for z in (z0,Q(2999,1000),Q(3)):
        if not (2 < z <= 3 and f4(z)>f3(z)>0):
            raise ArithmeticError("four-electron binding")
        values.append(dict(Z=str(z), E4_upper_Ha=interval(-f4(z)**2),
                           E3_lower_Ha=interval(-f3(z)**2), gap_upper_Ha=interval(f3(z)**2-f4(z)**2)))
    return dict(N=4, arb_bits=ctx.prec, certified_from=str(z0), through=3, certified=values,
                trial="RealLiAnionCert.X,Y", T=str(T), A_sum_inverse_r=str(A),
                B_pair=str(B), E_trial="T*s^2+(B-Z*A)*s, s=(Z*A-B)/(2*T)>0",
                bound_E3_at_2=str(l2), bound_E3_at_3=str(l3),
                parents=["real_he_exact_Nc_eq_two","real_he_temple_lower","real_li_three_lower"],
                convex_function="F_N(Z)=sqrt(-E(Z,N))=sup_psi max(0,(Z*A-B)/(2*sqrt(T)))",
                comparison="F4 >= (Z*A-B)/(2*sqrt(T)) > (3-Z)*sqrt(-L2)+(Z-2)*sqrt(-L3) >= F3",
                interval_rule="affine middle functions, verified at both endpoints",
                crossing_affine_bounds=interval(root))


if __name__=="__main__":
    result = {}
    for f in [four, two]:
        obj = f()
        print(obj["N"], obj["certified_from"], obj["certified"], flush=True)
        result[str(obj["N"])] = obj
    Path(__file__).with_name("continuum_trials.json").write_text(json.dumps(result,indent=2)+"\n")
