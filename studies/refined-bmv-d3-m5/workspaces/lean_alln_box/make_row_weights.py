"""Reduce the physical P contraction to one certified beta weight per distinct q axis."""
from collections import defaultdict
from functools import lru_cache
import re
from emit_tile_stages import SRC
from make_fast_cache_axes import word

@lru_cache(maxsize=None)
def indexed_atoms(n):
    src=SRC/("BoxInputPData.lean" if n=="P" else "BoxInput"+n+".lean")
    atoms=[tuple(map(int,s.split(", "))) for s in re.findall(r"⟨(-?\d+(?:, -?\d+){7})⟩",src.read_text())]
    ix=[{key:i for i,key in enumerate(sorted({(t[j],t[j+2],t[j+4]) for t in atoms}))} for j in (0,1)]
    return [(ix[0][r,u,d],ix[1][c,v,h],e,z) for r,c,u,v,d,h,e,z in atoms]

def declarations(n,S,name,values,w,beta_data,qcount,k):
    atoms=indexed_atoms(n);out=[]
    for major in (False,True):
        sums=[defaultdict(int) for _ in range(qcount)]
        for b,q,e,z in atoms:
            weight=abs(z)*(-1)**e if major else z
            for j,v in enumerate(beta_data[b][k]):sums[q][j+e]+=weight*v
        table=name+("MajorWeights" if major else "Weights")
        terms=f"({S}.terms.map BoxAxisIndex.majorSigned)" if major else S+".terms"
        out += [f"def {table} : Array Int := #[\n  "+",\n  ".join(word(w,sorted(row.items())) for row in sums)+"]",
                f"theorem {table}_at : ∀ j : Fin {qcount}, boxIndexQWeight {terms} ((1 <<< {w}:Nat):Int) {values} j.val={table}[j.val]?.getD 0 := by decide +kernel"]
    return out
