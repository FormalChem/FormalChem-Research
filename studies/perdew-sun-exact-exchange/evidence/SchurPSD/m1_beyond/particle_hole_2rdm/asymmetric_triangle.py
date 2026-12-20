"""An exact non-half-filled, unequal-weight triangle by univariate elimination."""
import json
from itertools import combinations
from pathlib import Path

import sympy as sp

OUT=Path(__file__).resolve().parent
R=sp.Rational


def main():
    # Side lengths 3,4,5; occupations are 2/5, 1/2, 3/5. All self radii = 1.
    d=[R(2,5),R(1,2),R(3,5)]
    edge=[(0,1),(1,2),(0,2)]
    w=[R(1,3),R(1,4),R(1,5)]
    upper=[min(d[i]*d[j],(1-d[i])*(1-d[j])) for i,j in edge]
    # Any extreme complex Hermitian contraction with 3 fixed diagonal entries
    # has at most one fractional eigenvalue: otherwise an r²-dimensional
    # Hermitian perturbation in the fractional subspace has a nonzero kernel
    # under its 3 real diagonal constraints. Convexity ensures an extreme maximizer.
    q=sum(d)
    f=1+(q-1)**2
    s=(f-sum(v*v for v in d))/2
    x,e=sp.symbols('x e')
    # The spectral equality fixes the sum of the three edges; e is their price.
    y=(e-w[2]*s-(w[0]-w[2])*x)/(w[1]-w[2])
    edges=[x,y,s-x-y]
    lower=sp.expand(d[2]*x+d[0]*y+d[1]*(s-x-y)-sp.prod(d))
    F=sp.Poly(4*sp.prod(edges)-lower**2,x).as_expr()
    # With the sum fixed, both determinant constraints share the same real
    # triple phase L=U. Thus 0<=x_i<=upper_i and F>=0 are necessary & sufficient.
    def feasible(level):
        lo,hi=R(0),upper[0]
        for expr,limit in zip(edges,upper):
            line=sp.Poly(expr.subs(e,level),x)
            slope,offset=line.nth(1),line.nth(0)
            a,b=sorted([-offset/slope,(limit-offset)/slope])
            lo=max(lo,a)
            hi=min(hi,b)
        if lo>hi:
            return False
        p=sp.Poly(F.subs(e,level),x)
        return p.eval(lo)>=0 or p.eval(hi)>=0 or (lo<hi and p.count_roots(lo,hi)>0)
    # sqrt(xyz) is concave on each positive fixed-sum simplex: for a
    # sum-zero direction v, (sum v_i/x_i)^2 <= 2 sum (v_i/x_i)^2, because
    # at most two terms have the sign of the sum. Extend by continuity.
    # The feasible objective levels form an interval.
    lo=s*sum(w)/3
    hi=s*max(w)+R(1,100)
    if not feasible(lo) or feasible(hi):
        raise ValueError('Invalid starting bracket')
    for _ in range(47):
        mid=(lo+hi)/2
        if feasible(mid):
            lo=mid
        else:
            hi=mid
    # Candidates: an interior vertical tangent (including singularities),
    # a boundary/determinant intersection, or a polygon vertex.
    lines=[expr-c for expr,limit in zip(edges,upper) for c in (0,limit)]
    candidates=[sp.discriminant(F,x)]
    candidates.extend(sp.resultant(F,line,x) for line in lines)
    candidates.extend(sp.resultant(a,b,x) for a,b in combinations(lines,2))
    root_polys=set()
    for expr in candidates:
        for fac,_ in sp.factor_list(expr)[1]:
            pol=sp.Poly(fac,e).clear_denoms(convert=True)[1].primitive()[1]
            if pol.degree()>0 and pol.count_roots(lo,hi):
                root_polys.add(tuple(map(int,pol.all_coeffs())))
    if len(root_polys)!=1:
        raise ValueError(root_polys)
    coeff=root_polys.pop()
    root=sp.Poly.from_list(coeff,e)
    if root.count_roots(lo,hi)!=1:
        raise ValueError('Could not isolate the maximizing root')
    fixed=R(3,5)*sum(v*v for v in d)
    density_integral=sum(v**R(4,3) for v in d)/(4*sp.pi/3)**R(1,3)
    obj=dict(d=list(map(str,d)),distances=[3,4,5],cell_radius=1,
             total_edge_square_sum=str(s),edge_energy_polynomial_descending=coeff,
             exact_isolating_interval=[str(lo),str(hi)],numerical_edge_energy=float((lo+hi)/2),
             exact_diagonal_energy=str(fixed),numerical_X=float(fixed+(lo+hi)/2),
             numerical_X_over_I=float((fixed+(lo+hi)/2)/density_integral))
    (OUT/'asymmetric_triangle.json').write_text(json.dumps(obj,indent=2)+'\n')
    print(json.dumps(obj,indent=2))
if __name__=='__main__':
    main()
