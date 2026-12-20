"""Produce the signed F1 row replay for K=18. All input and result lanes use shift (20,4)."""
from pathlib import Path
from merged_enclosure import factors, rounded


def main():
    k,l,d,bits = 18,98,48,256
    src = Path(__file__).resolve().parent
    stride = 3*d+1
    rows = {n:rounded(*args,k,l,d,bits,False) for n,args in factors().items()}
    mass = {n:sum(abs(c) for row in rr for c in row.values()) for n,rr in rows.items()}
    bound = mass["G"]**2*mass["H"] + mass["P"]**2*mass["Q"]
    width = (bound.bit_length()+8)//8*8
    for n,rr in rows.items():
        lines = ["import BoxRowLiteral", "", "namespace RefinedBMV.AllNCubic.Interior", ""]
        for i,row in enumerate(rr):
            data = []
            for pos,v in sorted(row.items()):
                l0,j = divmod(pos,2*d+1)
                data.append(f"{l0*stride+j}:{v}")
            lines.append(f'private def hard{n}row{i} : Int := boxRowLiteral {width} "{",".join(data)}"')
        names = ", ".join(f"hard{n}row{i}" for i in range(k+1))
        lines += [f"def boxHard{n}Rows : Array Int := #[{names}]", "", "end RefinedBMV.AllNCubic.Interior", ""]
        (src/f"BoxHard{n}Rows.lean").write_text("\n".join(lines))
    lines=[*(f"import BoxHard{n}Rows" for n in rows), "import BoxHard48", "",
           "namespace RefinedBMV.AllNCubic.Interior", "", "set_option maxHeartbeats 0",
           "set_option maxRecDepth 20000", "",
           f"private def hardWidth : Nat := {width}",
           f"private def hardSlots : Nat := {(l+1)*stride}",
           "private def hardModulus : Int := (1 <<< (hardWidth*hardSlots) : Nat)",
           "private def hardBias : Int := ((1 <<< (hardWidth-1) : Nat) : Int) *",
           "  ((hardModulus-1) / (((1 <<< hardWidth : Nat) : Int)-1))",
           "private def hardSigned : Int := boxRowTriple hardModulus boxHardGRows boxHardHRows 18 -",
           "  boxRowTriple hardModulus boxHardPRows boxHardQRows 18",
           f"private def hardExpected : Array BoxIntegerJet := #[{', '.join(f'BoxHard48Jet18_{i}' for i in range(88,99))}]",
           "", "theorem box_hard_signed_replay : (List.range 11).all (fun i =>",
           f"  let offset := hardWidth*({stride}*(88+i))",
           f"  let width := hardWidth*{d+1}",
           "  let block := ((hardSigned+hardBias) / ((1 <<< offset : Nat) : Int)) % ((1 <<< width : Nat) : Int)",
           "  block == boxUnsignedBlock hardWidth ((hardExpected[i]?.getD default).coeffs)) = true := by",
           "  decide +kernel", "", "end RefinedBMV.AllNCubic.Interior", ""]
    (src/"BoxHardReplay.lean").write_text("\n".join(lines))
    print(f"digit width={width}, stride={stride}, signed mass bits={bound.bit_length()}")


if __name__ == "__main__":
    main()
