"""Produce bounded kernel certificates for truncated axis values using signed differences."""
from math import comb, factorial
from pathlib import Path
import argparse
import re
from emit_tile_stages import SRC, write_module
from tile_source_layout import tile_geometry
from generate_series import axis


def word(width, items):
    payload = ",".join(f"{i}:{v}" for i,v in items if v)
    return f'boxRowLiteral {width} "{payload}"'


def full_mass(key, cap, k):
    r,u,d=key
    return factorial(cap)//factorial(k)*sum((-1)**(d-i)*comb(d,i)*(r+3*(u+i))**k for i in range(d+1))


def emit(n,tile,q_only=False):
    K,L,d,width,stride,_=tile_geometry(tile,n)
    terms=SRC/("BoxInputPData.lean" if n=="P" else f"BoxInput{n}.lean")
    atoms=[tuple(map(int,t.split(", "))) for t in re.findall(r"⟨(-?\d+(?:, -?\d+){7})⟩",terms.read_text())]
    head=tile.replace("BoxMargins","BoxTile")+"Axis"+n
    b=f"((1 <<< {width}:Nat):Int)"
    for dim,cap,stem in [(0,K,"Beta"),(1,L,"Q")]:
        if q_only and not dim:continue
        keys=sorted({(t[dim],t[dim+2],t[dim+4]) for t in atoms})
        for ni,key in enumerate(keys):
            tag=head+stem+str(ni)
            polys=[list(map(int,row.coeffs())) for row in axis(key,0,cap,d)]
            vals=[word(width,enumerate(row)) for row in polys]
            masses=[sum(map(abs,row)) for row in polys]
            maximum=max(full_mass(key,cap,k) for k in range(cap+1))
            if 2*maximum>=1<<width:raise ValueError((tag,maximum.bit_length(),width))
            rows=tag+("V" if not dim else "Cells")
            mass=tag+("M" if not dim else "Costs")
            lab=tag+"Label"
            body=[f"def {lab} : BoxQLabel := ⟨{key[0]},{key[1]},{key[2]}⟩",
                  f"def {rows} : Array Int := #[\n  "+",\n  ".join(vals)+"]",
                  f"def {mass} : Array Int := #["+ ",".join(map(hex,masses))+"]"]
            write_module(tag+"Data",["BoxAxisCache","BoxRowLiteral"],body)
            certs=[]
            def witness(j):
                return f"boxFastAxisWitness {lab} {cap} ({j}) {d} {b} ({rows}[{j}]?.getD 0) ({mass}[{j}]?.getD 0)"
            for k in range(0,cap+1,6):
                certs.append(f"theorem {tag}Cert{k} : ∀ j : Fin {min(6,cap+1-k)}, "+
                             witness(f"{k}+j.val")+" := by decide +kernel")
            parts=[]
            for i in range(0,len(certs),5):
                z=tag+"Checks"+str(i//5)
                write_module(z,[tag+"Data","BoxFastCacheData"],["set_option maxRecDepth 30000","set_option maxHeartbeats 0",*certs[i:i+5]])
                parts.append(z)
            name=tag+("Check" if not dim else "At")
            body=["set_option maxRecDepth 30000","set_option maxHeartbeats 0","",
                  f"theorem {name} (i : Fin {cap+1}) : "+witness("i.val")+" := by","  have hi := i.isLt"]
            for k in range(0,cap+1,6):
                stop=min(k+6,cap+1); pad="  "
                if stop<cap+1:
                    body.append(f"  by_cases h{k} : i.val<{stop}")
                    pad="  · "
                body+=[pad+f"have hj : {k}+(i.val-{k})=i.val := by omega",
                       pad.replace("· ","  ")+f"simpa only [hj] using {tag}Cert{k} (⟨i.val-{k},by omega⟩ : Fin {stop-k})"]
            if dim:
                packed=word(width,((stride*l+j,v) for l,row in enumerate(polys) for j,v in enumerate(row)))
                total=hex(sum(masses))
                write_module(tag+"WordData",["BoxRowLiteral"],[f"def {tag}Val0 : Int := {packed}",f"def {tag}M : Array Int := #[{total}]"])
                parts.append(tag+"WordData")
                body += [f"theorem {tag}Check : {lab}.qJet {cap} {d} {stride} {b} = {tag}Val0 ∧",
                         f"    {lab}.qMass {cap} {d} = {total} := by",
                         f"  apply box_fast_q_join {lab} {cap} {d} {stride} {width} {rows} {mass} _ _ (fun i => box_fast_axis_checked _ _ _ _ _ _ _ (by decide +kernel) (Nat.le_of_lt_succ i.isLt) (by decide +kernel) ({name} i)) <;> decide +kernel"]
            write_module(head+stem+"Part"+str(ni),[*parts,*(["BoxFastCacheAxis"] if dim else [])],body)
    print("axis cache generated",tile,n,flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('factor',choices=list("GHPQ"))
    a=p.parse_args();emit(a.factor,a.tile)
