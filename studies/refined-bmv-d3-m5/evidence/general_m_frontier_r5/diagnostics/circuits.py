"""A weighted AM-GM certificate for the full positive orthant of edge variables."""
from fractions import Fraction as Q
from affine import expansion, coefficients, source_bound
from collections import defaultdict
from math import comb
POS=("311","221","212")

def power(s):
    return tuple(map(int,s))
from mixed import axes_of,transform

def packed_chart(p,g,r):
    return ((power(p),r.denominator),(power(g),r.numerator))

# Each target is the exact midpoint of its two donors in the exponent lattice.
# Entries are (target, donor, allowed amount) for C_target+r C_donor >= 0.
PAIRS=(('113','212',Q(1,8)),('113','014',Q(1)),
       ('122','212',Q(1)),('122','032',Q(3,2)),
       ('131','221',Q(2,3)),('131','041',Q(6)))


def weights_ok(pairs):
    amounts={('113','212'):Q(1,16),('113','014'):Q(1),
             ('122','212'):Q(15,16),('122','032'):Q(1),
             ('131','221'):Q(1),('131','041'):Q(1)}
    total=defaultdict(Q)
    for target in ('113','122','131'):
        (a,ra),(b,rb)=[(d,r) for p,d,r in pairs if p==target]
        if any(int(a[k])+int(b[k])!=2*int(target[k]) for k in range(3)):
            raise ArithmeticError('non-midpoint')
        if ra*rb>4*amounts[target,a]*amounts[target,b]:
            return False
        total[a]+=amounts[target,a]
        total[b]+=amounts[target,b]
    return all(v<=1 for v in total.values())


def rows(pairs=PAIRS):
    for p in POS:
        yield p,((power(p),1),)
    for p,g,r in pairs:
        yield p+'+'+str(r)+'*'+g,packed_chart(p,g,r)


def bridge(chart,start=1,stop=63):
    base=1<<256
    if 2*source_bound(0,chart)>=base:
        raise ArithmeticError('coefficient decoding')
    co,_,_=expansion(base,chart,4)
    pol={k:coefficients(z,base,12) for k,z in co.items()}
    out=[]
    for n in range(start,stop+1):
        at=defaultdict(int)
        for (i,j,p,q),poly in pol.items():
            z=0
            for c in reversed(poly):z=z*n+c
            at[0,0,i*n+p,j*n+q]+=z
        at={k:c for k,c in at.items() if c}
        axes=axes_of(at)
        sign=transform(at,axes,0)
        out.append(dict(n=n,shape=list(map(len,axes)),**sign))
    return out


if __name__=='__main__':
    import json,sys
    start,stop=map(int,sys.argv[1:3])
    for key,chart in rows():
        if sys.argv[3:] and key not in sys.argv[3:]:continue
        rr=bridge(chart,start,stop)
        print(json.dumps(dict(chart=key,orders=rr)),flush=True)
