"""Select a carry-free radix for the exact integer source contraction of each factor."""
from collections import defaultdict
from pathlib import Path
from merged_enclosure import factors
from generate_series import axis


def main():
    src=Path(__file__).resolve().parent
    K,L,d,bits=18,98,48,256
    for name,(part,sb,sq,den) in factors().items():
        akeys={(m,u,h) for (m,r,u,v,x,h,j,e) in part}
        qkeys={(r,v,j) for (m,r,u,v,x,h,j,e) in part}
        def norms(keys,shift,size):
            return {k:[sum(abs(int(z)) for z in p.coeffs()[:d+1]) for p in axis(k,shift,size,d)] for k in keys}
        bp=norms(akeys,sb,K)
        qm={key:sum(row) for key,row in norms(qkeys,sq,L).items()}
        bound=max(sum(int(abs(c)*den)*bp[m,u,h][k]*qm[r,v,j]
                      for (m,r,u,v,x,h,j,e),c in part.items()) for k in range(K+1))
        width=max(8,(bound.bit_length()+8)//8*8)
        stride=2*d+max(key[-1] for key in part)+1
        cfg=f"boxHard{name}Layout"
        lines=["import BoxSeedRows",f"import BoxInput{name}",f"import BoxHard{name}Rows","",
               "namespace RefinedBMV.AllNCubic.Interior","",
               f"def {cfg} : BoxSeedLayout := ⟨{K},{L},{d},{bits},{width},{stride},952,145⟩",
               "","end RefinedBMV.AllNCubic.Interior",""]
        (src/f"BoxHard{name}Layout.lean").write_text("\n".join(lines))
        print(name,width,stride,flush=True)
        for k in ([0,4] if name=="H" else []):
            lines=[f"import BoxHard{name}Cached","","namespace RefinedBMV.AllNCubic.Interior","",
                   "set_option maxHeartbeats 0","set_option maxRecDepth 20000","",
                   f"theorem box_hard_{name.lower()}_source_{k} :",
                   f"    {cfg}.groupMass boxInput{name} {k} < {cfg}.sourceBase/2 ∧",
                   f"    {cfg}.makeRow boxInput{name} {k} = boxHard{name}Rows[{k}]?.getD 0 := by",
                   f"  rw [box_hard_h_cached_mass (⟨{k}, by decide +kernel⟩ : Fin 19)]",
                   f"  unfold BoxSeedLayout.makeRow",
                   f"  rw [box_hard_h_cached_pack (⟨{k}, by decide +kernel⟩ : Fin 19)]",
                   "  decide +kernel","","end RefinedBMV.AllNCubic.Interior",""]
            (src/f"BoxHard{name}Seed{k}.lean").write_text("\n".join(lines))


if __name__ == "__main__":
    main()
