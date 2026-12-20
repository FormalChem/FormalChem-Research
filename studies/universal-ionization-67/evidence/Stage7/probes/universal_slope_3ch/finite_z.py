"""Rational arithmetic for the fermionic bounds; Z>=1 and HPS spin degeneracy 2.
D=M_(s-1), H=M_s, M_j=((1+r)^(j+2)-(1-r)^(j+2))/(2r(j+2)).
After HPS (5.58), D*k*N <= (H+C)*A + H/r.
"""
from math import comb
from fractions import Fraction as F
from pathlib import Path
import json
import sympy as sp

def moment_ratio(s):
    # v=((1-r)/(1+r))^(1/denominator(s)). Prove H/D <= 1+(s/3)*r^2.
    den=s.denominator
    v=sp.Symbol('v')
    U=1+v**den
    V=1-v**den
    left=(s+2)*(U**2+s*V**2/3)*(1-v**int(den*(s+1)))
    right=2*(s+1)*U*(1-v**int(den*(s+2)))
    poly=sp.Poly(sp.expand(left-right),v)
    n=poly.degree()
    bern=[sum(F(poly.nth(j))*F(comb(k,j),comb(n,j)) for j in range(k+1)) for k in range(n+1)]
    assert min(bern)>=0
    return n

def run():
    # I0=8*pi/15, I53=8*pi/21, Ip=16*pi/105 at p=3.
    # c4=(15/8)*sqrt(7)*(56*1.456/(135*pi))^(1/3); pi>3.14.
    c4=F(2864,1000)
    assert (F(15,8)**6*7**3*(F(56,135)*F(1456,1000)/F(314,100))**2)<c4**6
    out={}
    for file in sorted(Path('.').glob('verified_*.json')):
        data=json.loads(file.read_text())
        s=F(data['s'])
        if not 4<=s<=5:continue
        k=F(data['kappa'])
        if data['s'] in out and F(out[data['s']]['k'])>=k: continue
        p=s/2
        # Log-convexity of M_j makes M_s/M_(s-1) increasing in s.
        major_s=s if s.denominator<=20 else F(-((-s.numerator*4)//s.denominator),4)
        b=major_s/3
        # Absolute multipole sum l>=2. For 2<=p<=5/2, sum_{n>=3}|binom(p,n)|
        # =1-p+binom(p,2). Project t^2 exactly (2/15); use 1/(2l+1)<=1/5 in tail.
        # For r<=1/3, (1+r^2)^(p-2)<=1+(p-2)/9 by concavity.
        remainder=F(4,15)*p*(p-1)*(1+(p-2)/9)+F(4,15)*(p-1)*(p-2)
        a=b+remainder
        degree=moment_ratio(major_s)
        # Monotonicity of probability L^p norms lets HPS 6.1,6.3 use p=3.
        kinetic=c4*(s*s-1)/15
        # In the nontrivial branch N>Z/k, use k^(2/3)<=(1+2k)/3.
        d=kinetic*(1+2*k)/3
        best=None
        for y0 in [F(j,100) for j in range(200,291)]:
            for c in [F(j,100) for j in range(45,81)]:
                if c/y0>F(1,3): continue
                # Lieb: (2-1/k)*y^2+1/y increasing for y>=1.
                assert 2*(2-1/k)>1
                small=(2-1/k)*y0**2+1/y0
                large=(d+a*c*c+1/c+(b*c+d*a*c*c)/y0**2)/k
                value=max(large,small)
                if best is None or value<best[0]:best=value,y0,c
        v,y0,c=best
        budget=F(-((-v.numerator*100)//v.denominator),100)
        out[data['s']]={'k':str(k),'slope':str(1/k),'C':str(budget),'split_cuberoot_Z':str(y0),
            'smearing_r_times_cuberoot_Z':str(c),'offdiag_ratio_r2':str(a),'diag_ratio_r2':str(b),
            'kinetic_upper':str(kinetic),'moment_majorant_s':str(major_s),'moment_bernstein_degree':degree}
    Path('finite_z.json').write_text(json.dumps(out,indent=2)+'\n')
    for s,d in out.items():print(s,d['slope'],d['C'])
if __name__=='__main__':run()
