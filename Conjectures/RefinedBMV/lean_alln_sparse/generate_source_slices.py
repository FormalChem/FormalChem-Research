from generate_terms import HERE, NS
from finite_form import interior_parts, substitute_la
from collections import defaultdict

def keys(p):
    return sorted({(-r,-m) for m,r,*_ in p})

def prod(x,y):
    return sorted({(r+s,m+n) for r,m in x for s,n in y})

def main():
    _,a,b,z,p=map(substitute_la,interior_parts())
    ns=NS+".Phase4AKronecker"
    out=["import Phase4AExtraction","import Phase4AInputPacked",f"namespace {ns}","open Phase4ASource MvPolynomial","noncomputable section","set_option maxRecDepth 10000"]
    for outer,factor,last,tail in [('Z',z,'A',a),('B',b,'B',b)]:
        raw=keys(factor)
        pairs=prod(raw,raw)
        allkeys=prod(pairs,keys(tail))
        f="z2a" if outer=="Z" else "b3"
        for stage,ks in [('pair',pairs),('triple',allkeys)]:
            name=stage+outer
            lookup="["+",".join(f"({m},{r})" for r,m in ks)+"]"
            out.append(f"private def {name}Keys : List Key := {lookup}")
            l=f"treeGroups tree{outer}" if stage=="pair" else f"pair{outer}"
            lp=f"sourceOuter tree{outer}" if stage=="pair" else f"layers pair{outer}"
            r=f"treeGroups tree{outer}" if stage=="pair" else f"treeGroups tree{last}"
            rp=f"sourceOuter tree{outer}" if stage=="pair" else f"sourceOuter tree{last}"
            lhs=f"({lp} * {rp})"
            out += [f"def {name} := extract {lhs} {name}Keys",
                    f"theorem recover{name} : layers {name} = {lhs} :=",
                    f"  recover_product ({l}) ({r}) {name}Keys (by decide +kernel) (by decide +kernel)"]
            for index,(rr,mm) in enumerate(ks):
                num=f"{f}Pair{index}" if stage=="pair" else f"{f}{index}Part0"
                lpack=f"packedTree{outer}" if stage=="pair" else f"packedpair{outer}"
                rpack=f"packedTree{outer if stage=='pair' else last}"
                out.extend([f"private theorem link{name}R{rr}M{mm} : pack ({lhs}.coeff ({mm},{rr})) = _root_.Phase4A.{num} := by",
                            f"  unfold sourceOuter\n  rw [← packed_product_slice ({l}) ({r}) {mm} {rr}, {lpack}, {rpack}" + "]" if lpack!=rpack else
                            f"  unfold sourceOuter\n  rw [← packed_product_slice ({l}) ({r}) {mm} {rr}, {lpack}]"])
                if stage=='pair': out[-1]+=' <;> rfl'
                else: out += [f"  exact eq_of_beq _root_.Phase4A.verify{'Z2a' if outer=='Z' else 'B3'}R{rr}M{mm}"]
            target=f"{f}Pairs" if stage=="pair" else f
            out += [f"theorem packed{name} : {name}.map packGroup = _root_.Phase4A.{target} := by",
                    f"  simp only [{name},extract,{name}Keys,List.map_cons,List.map_nil,packGroup, _root_.Phase4A.{target},"+
                    ",".join(f"link{name}R{rr}M{mm}" for rr,mm in ks)+"]"]
    out+=['''theorem packed_source_coeff (m r : Nat) :
    pack (sourceSquare.coeff (m,r)) =
    _root_.Phase4A.sourceSlice _root_.Phase4A.z2a _root_.Phase4A.b3 _root_.Phase4A.pTiny
      _root_.Phase4A.gap4 m r := by
  have structureEq : sourceSquare = layers tripleZ * layers tripleB -
      (sourceOuter treeP*sourceOuter treeP)*AddMonoidAlgebra.single (0:Nat×Nat) ((X 1:Poly)^4) := by
    rw [recovertripleZ,recovertripleB,recoverpairZ,recoverpairB]
    simp only [sourceSquare,gapFour,layer,pow_succ,pow_zero,one_mul]
    rfl
  have gap : pack ((X (1:Fin 5):Poly)^4) = _root_.Phase4A.gap4 := by
    rw [map_pow]
    change (MvPolynomial.eval _ (X (1:Fin 5):Poly))^4 = _
    rw [MvPolynomial.eval_X]
    decide +kernel
  rw [structureEq,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,map_sub,
    AddMonoidAlgebra.coeff_mul_single_zero,map_mul,gap,
    ← packed_product_slice tripleZ tripleB m r,sourceOuter,
    ← packed_product_slice (treeGroups treeP) (treeGroups treeP) m r,
    packedtripleZ,packedtripleB,packedTreeP]
  rfl''',"end",f"end {ns}"]
    (HERE/"Phase4ASourceSlices.lean").write_text("\n".join(out)+"\n")
if __name__=='__main__': main()
