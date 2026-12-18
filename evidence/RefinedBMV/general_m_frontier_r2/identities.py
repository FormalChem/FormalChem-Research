"""Independent confluent divided differences, literal finite word means, and reference cases."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial, comb, prod
import json

import mpmath as mp
import numpy as np

from continuous import coefficient_blocks
from reduced_search import divdiff
from quartic import finite_weight, EDGES, nested_moment, quintic


def cycle_products(b,m):
    d = len(b)
    terms = {}
    for w in product(range(d),repeat=m):
        key = tuple(sorted(w))
        z = prod(b[i][j] for i,j in zip(w,w[1:]+w[:1]))
        terms[key] = terms.get(key,0)+z
    return terms


def exact_average(h,terms,m):
    return sum(c*factorial(m-1)*divdiff([h[i] for i in w]) for w,c in terms.items())


def polynomial_mean(h,b,n,m):
    # Independent finite-n entry: exponentiation in matrices over C[z]/z^(m+1).
    d = len(h)
    eye = mp.eye(d)
    def mult(a,b):
        return [sum((a[i]*b[k-i] for i in range(max(0,k+1-len(b)),min(k+1,len(a)))),
                    mp.zeros(d)) for k in range(min(m+1,len(a)+len(b)-1))]
    p = [mp.diag([mp.exp(x/n) for x in h]),mp.matrix(b)]
    q = [eye]
    count = n+m
    while count:
        if count&1:
            q = mult(q,p)
        count //= 2
        if count:
            p = mult(p,p)
    return sum(q[m][i,i] for i in range(d))/comb(n+m,m)


def d3_identity():
    # Integer Gaussian entries keep all cycle products exactly integral.
    b = [[-2,1+2j,-1j],[1-2j,3,2+1j],[1j,2-1j,-1]]
    z = [x[i] for i,x in enumerate(b)]
    p = {(i,j):round(abs(b[i][j])**2) for i,j in EDGES}
    p.update({(j,i):p[i,j] for i,j in EDGES})
    tau = round((b[0][1]*b[1][2]*b[2][0]).real)
    def evaluate(w):
        actual = Q(0)
        for idx in product(range(3),repeat=4):
            cyc = prod(b[i][j] for i,j in zip(idx,idx[1:]+idx[:1]))
            actual += w(*idx)*int(cyc.real)
        pred = sum(p[i,j]*(4*w(i,i,i,j)*z[i]**2+4*w(i,j,j,j)*z[j]**2+
                           4*w(i,i,j,j)*z[i]*z[j]+2*w(i,i,j,j)*p[i,j]) for i,j in EDGES)
        for i in range(3):
            j,k = [s for s in range(3) if s!=i]
            pred += 4*w(i,i,j,k)*(p[i,j]*p[i,k]+2*z[i]*tau)
        assert actual==pred
        return str(actual)
    print(json.dumps(dict(check='d3_81_words',finite={n:evaluate(finite_weight((2,3,7),n))
                                                       for n in (1,2,3,4,8,24)})))
    # Coefficient of xy in W(0,x,x+y). An explicit failure of a mixed-gap strategy.
    w = nested_moment(1,1)
    c = [[0,1,1],[1,-4,1],[1,1,0]]
    value = sum(w(*idx)*prod(c[i][j] for i,j in zip(idx,idx[1:]+idx[:1]))
                for idx in product(range(3),repeat=4))
    assert value == -Q(1,20)
    print(json.dumps(dict(check='negative_mixed_gap_coefficient',B=c,coefficient=str(value))))


def reference():
    mp.mp.dps = 230
    for name,h in [('collision',[0,0,-50]),('near_collision',['0','-0.00000000000001','-3.5']),
                   ('wide',[50,1,-50])]:
        h = [mp.mpf(x) for x in h]
        b = [[mp.mpc(x)/5 for x in row] for row in
             [[2,1+2j,-1j],[1-2j,-3,1+1j],[1j,1-1j,0]]]
        d = len(h)
        bf = np.array(b,dtype=complex)
        shifted = np.array([float(x-max(h)) for x in h])
        blocks = coefficient_blocks(shifted,bf,8)*float(mp.exp(max(h)))
        for m in (3,4,6,8):
            terms = cycle_products(b,m)
            avg = exact_average(h,terms,m).real
            mat = mp.zeros((m+1)*d)
            for t in range(m+1):
                for i in range(d):
                    mat[t*d+i,t*d+i] = h[i]
                    if t<m:
                        for j in range(d):
                            mat[t*d+i,(t+1)*d+j] = b[i][j]
            eb = mp.expm(mat)
            block = factorial(m)*sum(eb[i,m*d+i] for i in range(d))
            err = abs(block-avg)/max(1,abs(avg))
            # Clustered knots lose digits in the reference DD; exp block has no small denominators.
            assert err < mp.mpf('1e-105')
            eq = sum(c*mp.exp(sum(h[i] for i in w)/m) for w,c in terms.items()).real
            fl = factorial(m)*np.trace(blocks[m]).real
            row = dict(check='confluent_reference',case=name,m=m,h=list(map(str,h)),
                       mean=mp.nstr(avg,48),defect=mp.nstr(avg-eq,48),
                       dd_block_error=mp.nstr(err,7),float_error=mp.nstr(abs(fl-avg)/max(1,abs(avg)),7))
            if m in (4,8):
                rows=[]
                for n in (16,256,4096,65536,1048576):
                    z = polynomial_mean(h,b,n,m).real
                    rows.append(dict(n=n,mean=mp.nstr(z,32),error_scaled=mp.nstr((z-avg)/max(1,abs(avg)),10)))
                row['finite_word_means'] = rows
            print(json.dumps(row),flush=True)


if __name__=='__main__':
    d3_identity()
    reference()
