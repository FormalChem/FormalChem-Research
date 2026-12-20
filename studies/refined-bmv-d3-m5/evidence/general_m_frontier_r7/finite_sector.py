"""Finite-order widening of the normalized PSD diagonal sector."""
from cone_orders import *
from fractions import Fraction as F
def rows():
    return sorted(set().union(*(rows_for(o) for o in permutations(range(3)) if o.index(2)<o.index(1))))
def works(n,c):
    a,b=c.numerator,c.denominator
    vals=coordinates(n);sc=[a**s[2]*b**(5-s[2]) for s in SLOTS]
    for r in rows():
        ws=[(j,v*sc[j]) for j,v in enumerate(r) if v]
        if any(sum(z[j]*v for j,v in ws)<0 for z in vals):return False
    return True
if __name__=='__main__':
    for n in (6,7,8):
        for c in map(F,['1/2','3/4','7/8','15/16','31/32','63/64','127/128','255/256','511/512','1023/1024']):
            if works(n,c):
                print(n,c,flush=True);break
