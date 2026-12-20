"""All binary physical spectra of the balanced sextic, with arbitrary multiplicities."""
import ordered_gram as og
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb
import json
from pathlib import Path
from functools import cache
@cache
def binary_structure(m):return og.model(m,2)
def run():
    og.structure=binary_structure
    gs=[]
    for k in range(2,7):
        w={}
        for t in combinations_with_replacement(range(2),6):
            h=sum(t)
            w[t]=comb(11,6-k)*(comb(k+h-1,k) if h else 0)-462*comb(h,k)
        g,status=og.gram(6,w)
        assert g is not None,(k,status)
        gs.append(g)
    (og.HERE/'binary.json').write_text(json.dumps(gs)+'\n')
if __name__=='__main__':run()
