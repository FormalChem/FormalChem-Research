"""Rebuild exact rotation identities by direct indexing, and certify PSD by LDL."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
from certificate_data import read
from spectral_bounds import enclosure

HERE=Path(__file__).resolve().parent

def positive_definite(a):
    # Fraction-free symmetric elimination after a common integer scaling.
    from math import lcm
    den=lcm(*(v.denominator for row in a for v in row))
    a=[[int(den*v) for v in row] for row in a]
    prior=1
    for i in range(len(a)):
        pivot=a[i][i]
        if pivot<=0:
            return False
        for j in range(i+1,len(a)):
            for k in range(j,len(a)):
                v=pivot*a[j][k]-a[i][j]*a[i][k]
                a[j][k],r=divmod(v,prior)
                assert r==0
        prior=pivot
    return True

def verify_box(m,h,radius,box,strict=True):
    d=len(h)
    labels=range(d)
    lookup={}
    anchors=list(product(labels,repeat=2)) if m==4 else [(a,a) for a in labels]
    assert m in (4,5) and len(anchors)==len(box['fractions'])
    for (a,c),packed in zip(anchors,box['fractions']):
        paths=[p for p in product(labels,repeat=(1 if m==4 else 2)) if a!=c or any(i!=a for i in p)]
        assert len(paths)==len(packed)
        center=[[Q(0) for _ in paths] for _ in paths]
        errors=[Q(0) for _ in paths]
        for i,p in enumerate(paths):
            assert len(packed[i])==i+1
            for j in range(i+1):
                q=paths[j]
                word=(a,)+p+((c,) if m==4 else ())+q[::-1]
                b=Q(packed[i][j])
                lookup[a,c,p,q]=lookup[a,c,q,p]=b
                l,u=enclosure(tuple(sorted(h[k] for k in word)),box['left'],box['right'],radius)
                center[i][j]=center[j][i]=b*(l+u)/2
                err=abs(b)*(u-l)/2
                assert err>=0
                errors[i]+=err
                if i!=j:
                    errors[j]+=err
        for i,err in enumerate(errors):
            center[i][i]-=err
        if not positive_definite(center):
            if strict:
                raise ArithmeticError(('interval PSD failed',a,c,box['left'],box['right']))
            return False
    for w in product(labels,repeat=m):
        if len(set(w))==1:
            continue
        total=0
        for s in range(m):
            v=w[s:]+w[:s]
            if m==4:
                key=(v[0],v[2],(v[1],),(v[3],))
            else:
                key=(v[0],v[0],v[1:3],v[3:][::-1])
            total+=lookup.get(key,0)
        assert total==m,(w,total)
    return True

def check(path):
    z=read(path.name)
    m,h,r=z['m'],z['h'],Q(z['radius'])
    assert 0<r<=1 and all(p>=0 for p in h) and h==sorted(set(h))
    last=0
    for box in z['boxes']:
        assert box['left']==last+1
        last=box['right']
        assert last=='inf' or last>=box['left']
        verify_box(m,h,r,box)
    assert last=='inf'
    return dict(m=m,log_spectra=h,perturbation=str(r),ranges=[[b['left'],b['right']] for b in z['boxes']],
                cyclic_residual=0,interval_diagonal_majorants='positive_definite')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    for path in [HERE/name for name in ('grid_4_4.json','grid_4_5.json','grid_5_3.json')]:
        print(json.dumps(check(path)),flush=True)
