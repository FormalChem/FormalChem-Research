"""Re-evaluate dyadic coordinates with mpmath and rigorous complex balls.

Finite inputs store x, A=diag(x^m); at infinity they store diag(H). In both
cases B=V* J V. All stored numbers denote the exact binary64 parameters.
"""
from math import comb, factorial
import json
from pathlib import Path

import numpy as np
from flint import acb, acb_mat, arb, ctx
from mpmath import mp


def diagonal(a):
    t = acb_mat(len(a), len(a))
    for i, x in enumerate(a):
        t[i, i] = x
    return t


def interpolation(h, order, exp):
    # [t^order]f(H+tB) only depends on f and its first order derivatives
    # (through order 'order') at each distinct node: the (0,order) block
    # of f(I tensor H + shift tensor B). Its annihilator divides
    # prod_{a in distinct(h)}(z-a)^(order+1).
    nodes = [z for z in sorted(set(h)) for _ in range(order+1)]
    v = [exp(z) for z in nodes]
    original = v[:]
    c = [v[0]]
    for j in range(1, len(nodes)):
        v = [(v[i+1]-v[i])/(nodes[i+j]-nodes[i]) if nodes[i+j]!=nodes[i]
             else original[i]/factorial(j) for i in range(len(v)-1)]
        c.append(v[0])
    return nodes, c


def mp_word(z, b, n, m):
    # Compute the Hermitian half-power jet, then Frobenius contractions.
    # For odd length insert A+tB once between the two halves.
    d = len(z)
    a = np.array([v**m for v in z], dtype=object)
    half = (n+m)//2
    coeff = [np.eye(d, dtype=object)]
    for _ in range(half):
        coeff = [a * coeff[0]] + [
            coeff[j-1] @ b + (coeff[j]*a if j < len(coeff) else 0)
            for j in range(1, min(m,len(coeff))+1)]
    def inner(x,y):
        return sum((v.conjugate()*w).real for v,w in zip(x.flat,y.flat))
    if (n+m)%2:
        val = sum(inner(w, coeff[m-j]*a) for j,w in enumerate(coeff) if m-j<len(coeff))
        val += sum(inner(w, coeff[m-1-j]@b) for j,w in enumerate(coeff)
                   if 0 <= m-1-j < len(coeff))
    else:
        val = sum(inner(w, coeff[m-j]) for j,w in enumerate(coeff) if m-j<len(coeff))
    return val/comb(n+m,m)


def mp_cont(z, b, m):
    # m! [t^m] Tr exp = (m-1)! Tr B [t^(m-1)] exp by cyclicity.
    nodes, coeff = interpolation(z, m-1, mp.exp)
    d = len(z)
    eye = np.eye(d,dtype=object)
    h = np.array(z,dtype=object)
    jet = [coeff[-1]*eye]
    for node,c in reversed(list(zip(nodes[:-1], coeff[:-1]))):
        weight = h-node
        jet = [jet[0]*weight+c*eye] + [
            jet[j-1]@b + (jet[j]*weight if j < len(jet) else 0)
            for j in range(1,min(m-1,len(jet))+1)]
    return factorial(m-1)*sum((u*v).real for u,v in zip(jet[-1].flat,b.T.flat))


def mpmath_value(p):
    m,n = p["m"],p["n"]
    z = list(map(mp.mpf,p["z"]))
    v = np.array([[mp.mpc(x,y) for x,y in row] for row in p["V"]], dtype=object)
    b = v.conj().T @ (np.array(p["J"],dtype=object)[:,None]*v)
    lhs = mp_word(z,b,n,m) if n else mp_cont(z,b,m)
    roots = [x**n if n else mp.exp(x/m) for x in z]
    rhs = np.linalg.matrix_power(np.array(roots,dtype=object)[:,None]*b,m).trace().real
    scale = mp.sqrt(sum(abs(u)**2 for u in b.flat))**m
    if not n:
        scale *= sum(map(mp.exp,z))
    return (lhs-rhs)/scale


def ball_word(z, b, n, m):
    # Literal left multiplication counts each of the binomial many words once.
    a = diagonal([x**m for x in z])
    d = len(z)
    jet = [diagonal([1]*d)] + [acb_mat(d,d) for _ in range(m)]
    for length in range(1,n+m+1):
        for j in range(min(m,length),max(0,length-n)-1,-1):
            jet[j] = a*jet[j]+(b*jet[j-1] if j else acb_mat(d,d))
    return jet[m].trace().real / comb(n+m,m)


def ball_cont(z, b, m):
    # Direct order m block via the forward Newton product, without truncation.
    # Use integer indices for distinct nodes: arb comparisons may be indeterminate.
    levels = sorted(set(z))
    h = [arb(x) for x in levels]
    grid = [v for v in h for _ in range(m+1)]
    initial = [x.exp() for x in grid]
    table = initial[:]
    d = len(z)
    jet = [diagonal([1]*d)] + [acb_mat(d,d) for _ in range(m)]
    result = arb(0)
    for j in range(1,len(grid)):
        table = [(table[i+1]-table[i])/(grid[i+j]-grid[i])
                 if (i+j)//(m+1)!=i//(m+1) else initial[i]/factorial(j)
                 for i in range(len(table)-1)]
        step = diagonal([arb(x)-grid[j-1] for x in z])
        for k in range(min(j,m),0,-1):
            jet[k] = step*jet[k]+b*jet[k-1]
        jet[0] = step*jet[0]
        if j>=m:
            result += table[0]*jet[m].trace().real
    return factorial(m)*result


def ball_value(p):
    m,n = p["m"],p["n"]
    z = list(map(arb,p["z"]))
    v = acb_mat([[acb(x,y) for x,y in row] for row in p["V"]])
    b = v.conjugate().transpose()*diagonal(p["J"])*v
    lhs = ball_word(z,b,n,m) if n else ball_cont(p["z"],b,m)
    roots = [x**n if n else (x/m).exp() for x in z]
    rhs = ((diagonal(roots)*b)**m).trace().real
    scale = sum(abs(u)**2 for u in b.entries()).sqrt()**m
    if not n:
        scale *= sum(x.exp() for x in z)
    return (lhs-rhs)/scale


def certify(p):
    if p["n"] and min(p["z"])<=0:
        raise ValueError("A must be positive definite")
    if any(s not in (-1,1) for s in p["J"]) or len(p["J"])!=len(p["V"]):
        raise ValueError("signature")
    if min(p["J"])<0 and p["m"]%2:
        raise ValueError("odd order requires a Gram factor")
    if min(p["J"])<0 and p["domain"]=="original_psd":
        raise ValueError("original E requires a Gram factor")
    for prec in (235,360,640,1200,2400):
        ctx.dps = mp.dps = prec
        ball = ball_value(p)
        if not ball.is_finite() or ball.rel_accuracy_bits() < 681:
            continue
        num = mpmath_value(p)
        if abs(num-mp.mpf(ball.mid())) > abs(num)*mp.mpf('1e-201'):
            continue
        result = dict(mp=mp.nstr(num,201), acb=ball.str(208), digits=prec,
                      sign=1 if ball>0 else -1 if ball<0 else 0)
        if result["sign"]<0:
            name = Path(__file__).with_name(f'negative_{p["seed"]}_{p["step"]}.json')
            name.write_text(json.dumps(dict(point=p,verification=result),indent=2))
            raise ArithmeticError(f"Strict negative requires independent replay: {name}")
        return result
    raise ArithmeticError(("unresolved ball or mpmath disagreement",p,ball))


if __name__=="__main__":
    import sys
    for path in sys.argv[1:]:
        p = json.loads(Path(path).read_text())["point"]
        print(json.dumps(certify(p)))
