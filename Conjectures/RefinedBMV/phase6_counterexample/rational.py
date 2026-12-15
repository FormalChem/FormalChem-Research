"""Standalone standard-library exact finite E sign at stored binary coordinates.

Run python3 -B rational.py extrema.json to replay every finite finalist.
Clearing a common denominator of all x_i and one of all V_ij multiplies
both traces by exactly the same strictly positive factor.
"""
from fractions import Fraction
from math import comb
import json
import sys


def scaled(values):
    q = [v.as_integer_ratio() for v in values]
    den = max(b for _,b in q)
    return [a*(den//b) for a,b in q],den


def signed_gram(v,s):
    flat,den = scaled([x for row in v for z in row for x in z])
    it = iter(flat)
    a = [[(next(it),next(it)) for _ in row] for row in v]
    d = len(v[0])
    b = [[(0,0)]*d for _ in range(d)]
    for i in range(d):
        for j in range(i,d):
            re = im = 0
            for row,k in zip(a,s):
                x,y = row[i]
                u,w = row[j]
                re += k*(x*u+y*w)
                im += k*(x*w-y*u)
            b[i][j],b[j][i] = (re,im),(re,-im)
    return b,den**2


def product(a,b):
    d = len(a)
    out = [[(0,0)]*d for _ in range(d)]
    for i,row in enumerate(a):
        for j in range(d):
            re = im = 0
            for k,(x,y) in enumerate(row):
                u,w = b[k][j]
                re += x*u-y*w
                im += x*w+y*u
            out[i][j] = re,im
    return out


def exact(p):
    d,m,n,z,v,s = [p[k] for k in ("d","m","n","z","V","J")]
    if not (n>=1 and m>=1 and d>=1 and len(z)==d and min(z)>0 and
            len(v)==len(s)>0 and all(len(row)==d for row in v) and
            all(k in (-1,1) for k in s) and all(len(c)==2 for row in v for c in row)):
        raise ValueError("invalid dimensions, signature or spectral roots")
    if p["domain"]=="original_psd":
        if min(s)!=1:
            raise ValueError("missing PSD Gram factor")
    elif p["domain"]!="even_indefinite_relaxation" or m%2:
        raise ValueError("invalid domain")
    x,dx = scaled(z)
    a = [q**m for q in x]
    b,db = signed_gram(v,s)
    eye = [[(int(i==j),0) for j in range(d)] for i in range(d)]
    zero = [[(0,0)]*d for _ in range(d)]
    jet = [eye]+[zero]*m
    for length in range(1,n+m+1):
        for j in range(min(m,length),max(0,length-n)-1,-1):
            add = product(b,jet[j-1]) if j else zero
            jet[j] = [[(u*a[i]+add[i][k][0],w*a[i]+add[i][k][1])
                       for k,(u,w) in enumerate(row)] for i,row in enumerate(jet[j])]
    target = [[(r*x[i]**n,c*x[i]**n) for r,c in row] for i,row in enumerate(b)]
    power = eye
    for _ in range(m):
        power = product(target,power)
    for mat in (jet[m],power):
        if sum(mat[i][i][1] for i in range(d))!=0:
            raise ArithmeticError("imaginary trace")
    count = comb(n+m,m)
    num = sum(jet[m][i][i][0]-count*power[i][i][0] for i in range(d))
    return Fraction(num,count*dx**(n*m)*db**m)


if __name__=="__main__":
    for path in sys.argv[1:]:
        with open(path) as f:
            data = json.load(f)
        points = [data["point"]] if "point" in data else [item["point"] for item in data]
        for p in points:
            if p["n"]:
                val = exact(p)
                print(p["domain"],p["n"],p["m"],p["d"],p["seed"],p["step"],
                      "positive" if val>0 else "negative" if val<0 else "zero")
                if val<0:
                    print(val)
