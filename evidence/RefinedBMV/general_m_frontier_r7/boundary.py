"""Phase-fiber and Schur-completion examples, using physical quintic weights."""
from itertools import product
from functools import cache
from math import comb,prod
from fractions import Fraction as Q
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent
@cache
def weight(n,roots,w):
    h=[1]+[0]*n
    for i in w:
        for j in range(1,n+1):h[j]+=roots[i]**5*h[j-1]
    return h[n]-comb(n+4,4)*prod(roots[i]**n for i in w)
def difference(n,roots,B,extra):
    # Only diagonal loops at vertex 2 change.
    res=0
    for w in product(range(3),repeat=5):
        trans=list(zip(w,w[1:]+w[:1]));c=trans.count((2,2))
        if c:
            res+=weight(n,roots,tuple(sorted(w)))*prod(B[i][j] for i,j in trans if (i,j)!=(2,2))*((B[2][2]+extra)**c-B[2][2]**c)
    return res
def seek():
    roots=(3,2,1)
    B=[[1,-6,-4],[-6,117,-12],[-4,-12,32]]
    vals=[difference(n,roots,B,1) for n in (6,7,8)]
    assert max(vals)<0
    rec=dict(roots=roots,rank_two=B,added_diagonal=1,unnormalized_differences=list(map(str,vals)))
    (HERE/'boundary.json').write_text(json.dumps(rec)+'\n')
    print(rec)
if __name__=='__main__':seek()
