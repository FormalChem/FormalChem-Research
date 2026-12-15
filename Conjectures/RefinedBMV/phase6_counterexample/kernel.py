"""Trace coefficient gradients. n=0 denotes the continuous limit."""
from functools import cache
from itertools import combinations, product
from math import comb, factorial

import numpy as np


@cache
def pairs(m):
    i,j = np.tril_indices(m+1)
    return i-j,j,np.cumsum(np.arange(m+1))


def square(t):
    i,j,k = pairs(len(t)-1)
    return np.add.reduceat(t[i]@t[j],k,axis=0)


def derivatives(h,b,n,m):
    # h = n log A for finite n. Compute derivatives in both h and B by
    # cyclically deleting one letter. Batch B and entrywise |B| together.
    eye = np.eye(len(h))
    jet = np.zeros((m+1,*b.shape),complex)
    if n:
        a = np.exp(h/n)
        jet[0],jet[1] = np.diag(a),b
        for bit in bin(n+m-1)[3:]:
            jet = square(jet)
            if bit=='1':
                u = jet*a
                u[1:] += jet[:-1]@b
                jet = u
        scale = (n+m)/comb(n+m,m)
        dh = (a/n)*jet[m].diagonal(axis1=-2,axis2=-1).real
    else:
        # Fréchet jets. The coefficient of t^j in exp(H+tB) has kernel
        # exp[h_i0,...,h_ij]. Evaluate confluent nodes without subtraction.
        # For scaled |h|<=1/4 the omitted tail relative to ||b_scaled||^j/j!
        # is bounded by exp(1/4)*(1/4)^16/16! before the doublings.
        k = max(0,int(np.ceil(np.log2(max(1.,-4*h.min())))))
        a,v = h/(2**k), b/(2**k)
        jet[0] = eye
        for step in range(m+15,0,-1):
            u = jet*a
            u[1:] += jet[:-1]@v
            jet = u/step
            jet[0] += eye
        jet[0] = np.diag(np.exp(a))
        for _ in range(k):
            jet = square(jet)
        scale = factorial(m)
        dh = jet[m].diagonal(axis1=-2,axis2=-1).real
    gb = jet[m-1]*scale
    return (gb+gb.conj().transpose(0,2,1))/2, scale*dh


def gaps(h,b,n,m):
    u = np.stack((b,abs(b)))
    gb,gh = derivatives(h,u,n,m)
    root = np.exp(h/(2*m))
    w = root[:,None]*root
    c = w*u
    pm = np.linalg.matrix_power(c,m-1)
    db = gb - (m*w)*pm
    dh = gh - (pm@c).diagonal(axis1=-2,axis2=-1).real
    delta = np.einsum("ijk,ikj->i",db,u).real/m
    return delta,db,dh


@cache
def shift_weights(n,k,levels):
    # Normalized phase-5 W_k. h_k / C(m+k-1,m-1) is the composition
    # average. The near-balanced comparison repeats n-m chosen slots.
    m = 5
    words = np.array(list(product(levels,repeat=m)))
    def coeff(arr,homogeneous):
        f = np.zeros((k+1,len(arr)))
        f[0] = 1
        steps = range(1,k+1) if homogeneous else range(k,0,-1)
        for w in arr.T:
            for j in steps:
                f[j] += w*f[j-1]
        return f[k]
    res = coeff(words,True)/comb(m+k-1,k)
    for I in combinations(range(m),n-m):
        res -= coeff(np.column_stack((words,words[:,I])),False)/(comb(m,n-m)*comb(n,k))
    res[np.ptp(words,axis=1)==0] = 0
    return res.reshape((len(levels),)*m)


def shift_tensor(n,k,levels):
    # Compact tensors for repeated-level corners expanded once per start.
    nodes, ix = np.unique(levels,return_inverse=True)
    return shift_weights(n,k,tuple(nodes))[np.ix_(*([ix]*5))]


def shift_grad(weight,b):
    # Each derivative opens the same cyclically symmetric trace.
    g = np.einsum("abcde,bc,cd,de,ea->ba",weight,b,b,b,b,optimize=True)
    return 2.5*(g+g.conj().T)
