"""Exact W_k for three-level quintic finalists, separate from the E defect."""
from fractions import Fraction
from itertools import combinations,product
from math import comb,prod

from geometry import corner_ratio
from rational import signed_gram


def kernel(g,n,k):
    # Coefficient of s^(n-k) after replacing each of the five levels by s+g.
    # Compare h_n/C(n+4,4) with the mean over the C(5,n-5) balanced words.
    h = [1]+[0]*k
    for x in g:
        for j in range(1,k+1):
            h[j] += x*h[j-1]
    balanced = 0
    for add in combinations(g,n-5):
        balanced += sum(prod(t) for t in combinations(g+add,k))
    return h[k]/comb(4+k,k)-balanced/(comb(5,n-5)*comb(n,k))


def shifted(p):
    n,k,d = p["n"],p["shift"],p["d"]
    levels = sorted(set(p["z"]))
    if len(levels)!=3 or p["m"]!=5 or n not in (7,8):
        raise ValueError("three-level shifted target")
    rho = corner_ratio(p)
    g = [levels.index(x) for x in p["z"]]
    b,_ = signed_gram(p["V"],p["J"])
    by_count = {}
    for word in product(range(d),repeat=5):
        indices = tuple(sorted(g[i] for i in word))
        if indices[0]==indices[-1]:
            continue
        re,im = 1,0
        for i,j in zip(word,word[1:]+word[:1]):
            x,y = b[i][j]
            re,im = re*x-im*y,re*y+im*x
        by_count[indices] = by_count.get(indices,0)+re
    values = [Fraction(0),rho,Fraction(1)]
    total = sum(w*kernel(tuple(values[j] for j in I),n,k) for I,w in by_count.items())
    squared = sum(r*r+c*c for row in b for r,c in row)
    # The normalized guide has an irrational denominator in general.
    # Record its sign and squared magnitude as exact rationals.
    return dict(sign=(total>0)-(total<0),rho=str(rho),square=str(total**2/squared**5))
