"""Choose the factor-input radix from the absolute mass of each separated axis."""
from functools import lru_cache
import json
import re
from pathlib import Path
from merged_enclosure import BASE
from generate_series import axis

SRC=BASE/"lean_alln_box"


@lru_cache(maxsize=None)
def tile_geometry(tile,n):
    info=json.loads((SRC/".olean_box"/(tile+"_planes")/"layout.json").read_text())
    K,L,d=info["betaCap"],info["qCap"],info["degree"]
    f=SRC/("BoxInputPData.lean" if n=="P" else f"BoxInput{n}.lean")
    terms=[tuple(map(int,s.split(", "))) for s in re.findall(r"⟨(-?\d+(?:, -?\d+){7})⟩",f.read_text())]
    B={ (r,u,g) for r,_,u,_,g,_,_,_ in terms}
    Q={ (r,u,g) for _,r,_,u,_,g,_,_ in terms}
    beta={t:[sum(abs(int(c)) for c in row.coeffs()) for row in axis(t,0,K,d)] for t in B}
    q={t:sum(abs(int(c)) for row in axis(t,0,L,d) for c in row.coeffs()) for t in Q}
    bound=max(sum(abs(w)*beta[r,u,g][k]*q[c,v,h] for r,c,u,v,g,h,e,w in terms) for k in range(K+1))
    width=max(8,(bound.bit_length()+8)//8*8)
    return K,L,d,width,2*d+max(t[-2] for t in terms)+1,info
