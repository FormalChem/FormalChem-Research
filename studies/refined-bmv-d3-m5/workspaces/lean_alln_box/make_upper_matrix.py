"""Group physical weights once per factor and dyadic precision."""
from functools import lru_cache
from collections import defaultdict
import re
from emit_tile_stages import SRC,write_module

@lru_cache(maxsize=None)
def make(n,p):
    S="BoxLeading18"+n+"Source";group="BoxUpper"+n+"BetaGroups";m="BoxUpper"+n+"Matrix"+str(p)
    atoms=[tuple(map(int,x.split(", "))) for x in re.findall(r"⟨(-?\d+(?:, -?\d+){7})⟩",(SRC/("BoxInputPData.lean" if n=="P" else "BoxInput"+n+".lean")).read_text())]
    bd,qd=[{k:i for i,k in enumerate(sorted({(a[j],a[j+2],a[j+4]) for a in atoms}))} for j in range(2)]
    N=len(bd);M=len(qd);groups=defaultdict(list)
    for r,c,u,v,d,h,e,w in atoms:
        i=bd[r,u,d];groups[i].append((i,qd[c,v,h],e,w))
    prefix=["set_option maxRecDepth 40000","set_option maxHeartbeats 0"]
    body=prefix+[f"def {group} : Array (List BoxAxisIndex) := #["]
    for i in range(N):
        cells=", ".join("⟨"+",".join(map(str,x))+"⟩" for x in groups[i])
        body.append("  ["+cells+("]," if i+1<N else "]]"))
    write_module(group+"Data",[S],body)
    pmods=[]
    for i in range(0,N,8):
        tag=group+"Check"+str(i//8);g=group+f"_part{i}"
        write_module(tag,[group+"Data","BoxUpperGroup"],prefix+[
            f"theorem {g} : ∀ j : Fin {min(8,N-i)}, boxUpperBetaGroup {S}.terms ({i}+j.val)={group}[{i}+j.val]?.getD [] := by decide +kernel"])
        pmods.append(tag)
    body=prefix+[f"theorem {group}_at (i : Fin {N}) : boxUpperBetaGroup {S}.terms i.val={group}[i.val]?.getD [] := by","  have hi := i.isLt"]
    for i in range(0,N,8):
        stop=min(i+8,N);pre="  "
        if stop<N:body.append(f"  by_cases hh{i} : i.val<{stop}");pre="  · "
        body += [pre+f"have E : {i}+(i.val-{i})=i.val := by omega",pre.replace("· ","  ")+f"simpa only [E] using {group}_part{i} (⟨i.val-{i},by omega⟩ : Fin {stop-i})"]
    write_module(group,pmods,body)
    data=[[0]*M for i in range(N)]
    for i,row in groups.items():
        for _,j,e,z in row:data[i][j]+=-(-((1<<p)*abs(z))//22**e)
    write_module(m+"Data",["BoxUpperMatrix"],[f"def {m} : Array (Array Int) := #["+ ",\n  ".join('#['+','.join(map(hex,row))+']' for row in data)+"]"])
    body=prefix+[
        f"private theorem values : ∀ i : Fin {N}, ∀ j : Fin {M}, boxUpperGroupSum ({group}[i.val]?.getD []) {p} j.val=({m}[i.val]?.getD #[])[j.val]?.getD 0 := by decide +kernel",
        f"theorem {m}_at (i : Fin {N}) (j : Fin {M}) : boxUpperMatrixCell {S}.terms {p} i.val j.val=({m}[i.val]?.getD #[])[j.val]?.getD 0 := by",
        f"  rw [box_upper_matrix_group,{group}_at i]; exact values i j"]
    write_module(m,[group,m+"Data"],body)
    return m,N,M

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument("factor");p.add_argument("precision",type=int)
    a=p.parse_args();print(make(a.factor,a.precision))
