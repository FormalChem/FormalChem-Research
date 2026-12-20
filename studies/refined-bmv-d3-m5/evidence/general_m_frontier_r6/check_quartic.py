"""Replay rational certificates directly in the four original indeterminates."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import json
from certificate_data import read

HERE = Path(__file__).resolve().parent
ONE = {(0,0,0,0): F(1)}
X,Y,Z,W = ({tuple(int(i==j) for i in range(4)):F(1)} for j in range(4))

def plus(*polys):
    result=Counter()
    for poly in polys:
        result.update(poly)
    return {k:v for k,v in result.items() if v}

def times(a,b):
    r=Counter()
    for k,v in a.items():
        for l,w in b.items():
            r[tuple(x+y for x,y in zip(k,l))]+=v*w
    return {k:v for k,v in r.items() if v}

def scale(p,a):
    return {k:v*a for k,v in p.items() if a*v}

def perm(p,order):
    return {tuple(k[i] for i in order):v for k,v in p.items()}

def feature(b,index):
    if b['basis']=='explicit':
        return {(i,j,k,0):F(c) for i,j,k,c in index}
    assert b['basis']=='monomial'
    i,j,k=index
    poly={(i,k,j,0):F(1)}
    degree=i+j+k
    parity=b['parity']
    if parity is None:
        return plus(poly,{(degree,0,0,0):F(-1)})
    if i!=j:
        poly=plus(poly,{(j,k,i,0):F((-1)**parity)})
    if parity==0:
        c=F(-1) if i!=j else F(-1,2)
        poly=plus(poly,{(degree,0,0,0):c,(0,0,degree,0):c})
    return poly

def check_blocks(blocks,total):
    avg=scale(plus(X,Y,Z,W),F(1,4))
    contributions=[]
    count=0
    for b in blocks:
        assert b['family']=='opposite'
        powers=b['denominator_powers']
        assert powers==[0,0,powers[2],0,0,0,0] and 0<=powers[2]<=total<=1
        fs=[feature(b,ix) for ix in b['indices']]
        if 'transform' in b:
            assert all(len(row)==len(fs) for row in b['transform'])
            fs=[plus(*(scale(f,F(a)) for a,f in zip(row,fs))) for row in b['transform']]
        size=len(fs)
        ds=list(map(F,b['ldl_pivots']))
        mat=[list(map(F,row)) for row in b['matrix']]
        assert size==len(ds)==len(mat)==len(b['unit_lower_columns'])
        assert all(d>0 for d in ds) and all(len(row)==size for row in mat)
        lower=[[int(i==j) for j in range(size)] for i in range(size)]
        for j,col in enumerate(b['unit_lower_columns']):
            assert len(col['numerators'])==size-j-1 and col['denominator']>0
            for i,c in enumerate(col['numerators'],j+1):
                lower[i][j]=F(c,col['denominator'])
        assert all(mat[i][j]==sum(lower[i][k]*lower[j][k]*ds[k] for k in range(size))
                   for i,j in product(range(size),repeat=2))
        count+=size
        node=(0,3,2,1)
        form=plus(*(times(f,perm(plus(*(scale(g,c) for g,c in zip(fs,row))),node))
                    for f,row in zip(fs,mat)))
        weights={'one':ONE,'xz':times(X,Z),'p':scale(plus(X,Z),F(1,2)),
                 'x':X,'opposite_nodes':times(Y,W)}
        form=times(form,weights[b['weight']])
        if b['weight']=='x':
            form=plus(form,perm(form,(2,1,0,3)))
        if total>powers[2]:
            form=times(form,avg)
        contributions.append(plus(form,perm(form,(1,2,3,0))))
    return plus(*contributions),count

def stretch(p,root):
    return {tuple(a*root for a in k):v for k,v in p.items()}

def check(n):
    data=read(f'quartic_{n}.json')
    assert data['n']==n and (data['mode'],data['root']) in [('bridge',1),('direct',2)]
    total=data['common'][2]
    assert data['common']==[0,0,total,0,0,0,0]
    main,p=check_blocks(data['blocks'],total)
    correction,q=check_blocks(data['bridge'],0)
    root=4 if data['mode']=='bridge' else data['root']
    h={(root*i,root*j,root*k,root*(n-i-j-k)):2 for i in range(n+1) for j in range(n-i+1)
       for k in range(n-i-j+1)}
    assert n*root%4==0
    h=plus(h,{(n*root//4,)*4:-2*comb(n+3,3)})
    den=stretch(scale(plus(X,Y,Z,W),F(1,4)),4) if total else ONE
    rhs=times(h,den)
    assert data['mode']=='bridge' or (not correction and not total)
    residual=plus(stretch(main,4) if data['mode']=='bridge' else main,times(den,correction),scale(rhs,-1))
    assert not residual,(n,list(residual.items())[:5])
    return dict(n=n,blocks=len(data['blocks'])+len(data['bridge']),positive_pivots=p+q,
                target_monomials=len(rhs),polynomial_residual_terms=len(residual),ldl_residual=0)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    for n in (1,2,3,5,6,7,9,10,13,14,15):
        print(json.dumps(check(n)),flush=True)
