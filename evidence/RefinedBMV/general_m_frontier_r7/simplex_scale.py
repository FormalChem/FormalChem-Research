"""Check occupancy comparisons with an explicit tolerance for diagonal congruence."""
from simplex import *
from fractions import Fraction as F
from itertools import permutations
from math import comb
from quintic import weight
if __name__=='__main__':
    orig=sorted({primitive(r) for r in simplex_rows().values() if min(r)<0})
    if sys.argv[1]=='orders':
        for h,m,l in permutations(range(3)):
            rs={primitive(tuple(x*comb(s[h],i)*comb(s[h]+s[m]-i,j) if i<=s[h] else 0 for x,s in zip(r,SLOTS))) for r in orig for i in range(6) for j in range(6-i)}
            sign=[r for r in rs if min(r)<0]
            negative=sum(any(sum(x*weight(s,n,roots) for x,s in zip(r,SLOTS))<0 for n in (1,5,6,7,20) for roots in [(1,1,3),(1,3,3),(1,2,4),(3,4,5)]) for r in sign)
            print(h,m,l,len(sign),negative,flush=True)
    else:
        for ratio in map(F,sys.argv[1:]):
            rec=[]
            for rr in orig:
                r=primitive([v*(ratio.numerator if v<0 else ratio.denominator) for v in rr])
                co,_=source(r)
                bad=[n for n in [1,6,7,16,40] if finite(co,n)[2]]
                rec.append(bad)
            print(ratio,rec,flush=True)
