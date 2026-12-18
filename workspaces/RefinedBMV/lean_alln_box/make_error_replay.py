from pathlib import Path
from merged_enclosure import check


def emit(rows,norms,upper,low,mass):
    src = Path(__file__).resolve().parent
    degree, lmax = 48,98
    exprs = []
    modules = []
    for label,planes,old_stride,stride in (
        ("Mass",mass,1,1),("LowerNorm",norms,1,1),("UpperNorm",upper,1,1),
        ("MajorJet",low,2*degree+1,3*degree+1)):
        totals = {n:sum(sum(row.values()) for row in rr) for n,rr in planes.items()}
        bound = totals["G"]**2*totals["H"] + totals["P"]**2*totals["Q"]
        width=(bound.bit_length()+8)//8*8
        names=[]
        for n,rr in planes.items():
            name=f"BoxHard{label}{n}"
            names.append(name)
            lines=["import BoxRowLiteral","","namespace RefinedBMV.AllNCubic.Interior",""]
            for k,row in enumerate(rr):
                vals=[]
                for i,c in sorted(row.items()):
                    assert c>=0
                    if c:
                        l,j=divmod(i,old_stride)
                        vals.append(f"{l*stride+j}:{c}")
                lines += [f'private def r{k} : Int := boxRowLiteral {width} "{",".join(vals)}"']
            rowNames=", ".join(f"r{k}" for k in range(len(rr)))
            lines += [f"def {name}Rows : Array Int := #[{rowNames}]","","end RefinedBMV.AllNCubic.Interior",""]
            (src/(name+".lean")).write_text("\n".join(lines))
        module=f"BoxHard{label}"
        modules.append(module)
        fn=f"boxHard{label}At"
        exprs.append(fn)
        lines=[*(f"import {name}" for name in names), "", "namespace RefinedBMV.AllNCubic.Interior", "",
               f"private def radix : Int := (1 <<< {width} : Nat)",
               f"private def modulus : Int := (1 <<< {width*stride*(lmax+1)} : Nat)",
               f"private def positive := boxRowTriple modulus {names[0]}Rows {names[1]}Rows 18",
               f"private def negative := boxRowTriple modulus {names[2]}Rows {names[3]}Rows 18",
               f"def {fn} (l : Nat) : Int :=",
               f"  let z := (positive+negative) / ((1 <<< ({width*stride}*l) : Nat) : Int)",
               ("  z % radix" if stride==1 else
                f"  (z % ((1 <<< {width*(degree+1)} : Nat) : Int)) % (radix-1)"),
               "", "end RefinedBMV.AllNCubic.Interior",""]
        (src/(module+".lean")).write_text("\n".join(lines))
        print(label, width, flush=True)
    lines=[*(f"import {m}" for m in modules), "import BoxHard48", "",
           "namespace RefinedBMV.AllNCubic.Interior","", "set_option maxRecDepth 20000",
           "set_option maxHeartbeats 0", "",
           f"private def expected : Array BoxIntegerJet := #[{', '.join(f'BoxHard48Jet18_{l}' for l in range(88,99))}]",
           "", "theorem box_hard_error_replay : (List.range 11).all (fun i =>",
           "  let l := i+88", "  let rounding := boxHardUpperNormAt l - boxHardLowerNormAt l",
           "  let tail := boxHardMassAt l - boxHardMajorJetAt l",
           "  decide (0 ≤ rounding ∧ 0 ≤ tail ∧ rounding+tail = (expected[i]?.getD default).err)) = true := by",
           "  decide +kernel","","end RefinedBMV.AllNCubic.Interior",""]
    (src/"BoxHardErrors.lean").write_text("\n".join(lines))


if __name__ == "__main__":
    result = check({18:list(range(88,99))},48,256,replay=emit)
    assert all(ok for _,_,ok in result)
