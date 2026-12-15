"""Pure integer interval proof. Arguments and coefficients are exact rationals."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial
import json
from pathlib import Path
import sys

S = 1 << 76
def ceil(a,b): return -((-a)//b)
def enc(q): return q.numerator*S//q.denominator,ceil(q.numerator*S,q.denominator)
def plus(a,b): return a[0]+b[0],a[1]+b[1]
def neg(a): return -a[1],-a[0]
def mul(a,b):
    x = [i*j for i in a for j in b]
    return min(x)//S,ceil(max(x),S)

@lru_cache(maxsize=120000)
def elementary(kind,x):
    x=F(x)
    # On |z|<=1/8 the degree-18 Taylor remainder is <=2*(1/8)^19/19! < 1/S.
    k=0
    while abs(x)>F(1,8):
        k+=1
        x/=2
    z=enc(x)
    term=(S,S)
    total=term
    for j in range(1,19):
        lo,hi=mul(term,z)
        term=(lo//j,ceil(hi,j))
        if kind=='exp' or j%4==0: total=plus(total,term)
        elif j%4==2: total=plus(total,neg(term))
    lo,hi=total
    total=(lo-1,hi+1)
    for _ in range(k):
        total=mul(total,total)
        if kind=='cos': total=(2*total[0]-S,2*total[1]-S)
    return total

# Bernstein ordinates on [-1,1], at the channel truncation degree.
BERN={2:[[1,1,1],[-1,0,1],[1,-2,1]],
      3:[[1,1,1,1],[-1,F(-1,3),F(1,3),1],[1,-1,-1,1],[-1,3,-3,1]]}
def certify(path):
    obj=json.loads(path.read_text())
    s,k=F(obj['s']),F(obj['kappa'])
    n=obj['channels']
    assert 1<=s<=2*n+1 and 0<k<1 and n in (3,4)
    terms=[(l,kind,F(f),F(c)) for l,kind,f,c in obj['terms']]
    assert all(0<=l<n and kind in ('cos','exp') and f>=0 and c>=0 for l,kind,f,c in terms)
    p=s-1
    terms2=[(0,'exp',p,(1-k)/2),(0,'exp',-(s+1),F(1,2)),(0,'exp',-p,-k/2)]
    for l in range(1,n):
        terms2.extend([(l,'exp',p-2*l,F(1,2)),(l,'exp',-(s+1+2*l),F(1,2))])
    terms2.extend((l,kind,-f if kind=='exp' else f,-c) for l,kind,f,c in terms)
    # For u>=3 divide by exp(pu), discard positive monopole decay;
    # use |P_l(t)|<=1 and |Bochner basis|<=1.
    tail=enc((1-k)/2)
    for rate,weight in [(2*p,k/2),(p,sum(c for l,kind,f,c in terms))]+[
            (rate,F(1,2)) for l in range(1,n) for rate in (2*l,p+s+1+2*l)]:
        tail=plus(tail,neg(mul(enc(weight),elementary('exp',-3*rate))))
    assert tail[0]>0
    B=BERN[n-1]
    coords=[(l,kind,f,enc(c)) for l,kind,f,c in terms2]
    @lru_cache(None)
    def ordinates(u):
        a=[(0,0)]*n
        for l,kind,f,c in coords:
            a[l]=plus(a[l],mul(c,elementary(kind,f*u)))
        return tuple(sum(mul(a[l],enc(F(B[l][j])))[0] for l in range(n)) for j in range(n))
    def positive(v,m,depth=0):
        if min(v)>m: return True
        if min(v[0],v[-1])<=m or depth>=16: return False
        rows=[v]
        while len(rows[-1])>1:
            h=rows[-1]
            rows.append([(a+b)//2 for a,b in zip(h,h[1:])])
        return positive([h[0] for h in rows],m,depth+1) and positive([h[-1] for h in reversed(rows)],m,depth+1)
    # For every fixed angle, interpolation error is <= sup|Q_uu|*h^2/8.
    # All cosine and decreasing exponential second derivatives bounded at u=0.
    static=sum(abs(c)*f*f for l,kind,f,c in terms2 if kind=='cos' or f<=0)
    growing=[(f,enc(abs(c)*f*f)) for l,kind,f,c in terms2 if kind=='exp' and f>0]
    todo=[(F(0),F(3),0)]
    count=depthmax=0
    while todo:
        a,b,depth=todo.pop()
        M=enc(static)[1]+sum(mul(c,elementary('exp',f*b))[1] for f,c in growing)
        v=F(M)*(b-a)**2/8
        penalty=ceil(v.numerator,v.denominator)
        if all(positive(ordinates(x),penalty) for x in (a,b)):
            count+=1
            depthmax=max(depth,depthmax)
        else:
            if depth>=21: raise ArithmeticError((str(a),str(b),path.name))
            mid=(a+b)/2
            todo.extend([(mid,b,depth+1),(a,mid,depth+1)])
    return {'s':obj['s'],'channels':n,'kappa':str(k),'slope':str(1/k),'terms':len(terms),
            'compact_intervals':count,'max_depth':depthmax,'scaled_tail_lower':str(F(tail[0],S)),
            'status':'integer_interval_proof_passed'}

if __name__=='__main__':
    assert 2*S<8**19*factorial(19)
    for arg in sys.argv[1:]:
        path=Path(arg)
        result=certify(path)
        path.with_name(path.name.replace('candidate_','verified_')).write_text(json.dumps(result,indent=2)+'\n')
        print(result,flush=True)
