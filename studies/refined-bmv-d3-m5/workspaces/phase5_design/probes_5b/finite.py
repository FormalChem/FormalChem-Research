"""Exact finite chart construction, with the pole denominators omitted."""
from functools import cache
from itertools import product
from math import prod, comb
from pathlib import Path
import sys
import flint
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "evidence/general_m_frontier_r5"))
import verify_d3_quartic_zero_gap as r5

ctx = flint.fmpz_mpoly_ctx.get(("U", "V"), "lex")
u, v = ctx.gens()
one = ctx.constant(1)

def kernel(n, x, y):
    roots = (one, x, x*y)
    @cache
    def w(slot):
        h = [one] + [0*one]*n
        for i in slot:
            t = roots[i]**4
            for j in range(1, n+1):
                h[j] += t*h[j-1]
        return h[n] - comb(n+3,3)*prod(roots[i] for i in slot)**n
    return w

def build(n, x=1+u, y=1+v):
    w = kernel(n, x, y)
    @cache
    def coefficient(p):
        return sum(c * prod(w(s) for s in slots)
                   for (q, slots), c in r5.border().items() if q == p)
    for name, row in r5.certificate_rows():
        # g_e=(r_j^4-r_i^4) r_j^(2n-4). Strip common Laurent monomials.
        highest = tuple(max(col) for col in zip(*(p for p, _ in row)))
        terms = []
        for p, c in row:
            a, b, d = (k-t for k, t in zip(highest, p))
            terms.append(((2*n-4)*(a+b+d)+4*d,(2*n-4)*(b+d),
                          c*coefficient(p)*(x**4-1)**a*((x*y)**4-1)**b*(y**4-1)**d))
        i0, j0 = (min(col) for col in list(zip(*terms))[:2])
        yield name, sum(f*x**(i-i0)*y**(j-j0) for i,j,f in terms)

if __name__ == '__main__':
    for n in (1,2,3,4,5,8,10,16):
        for name,f in build(n):
            print(n, name, len(f), f.degrees(), sum(c<0 for c in f.coeffs()),flush=True)
