from collections import defaultdict
from generate_terms import HERE,NS
from finite_form import interior_parts,substitute_la

def represent(points,d):
    if d<0:
        assert len(points)==1
        return f"(Phase4AHorner.constant ({next(iter(points.values()))}))"
    by=defaultdict(dict)
    for k,c in points.items():
        by[k[d]][k[:d]]=c
    degrees=sorted(by,reverse=True)
    deg=degrees[0];expr=represent(by[deg],d-1)
    for n in degrees[1:]:
        expr=f"(Phase4AHorner.shift {d} {deg-n} {represent(by[n],d-1)} {expr})"
        deg=n
    return f"(Phase4AHorner.shift {d} {deg} (Phase4AHorner.constant 0) {expr})" if deg else expr


def main():
    _,a,b,z,p=map(substitute_la,interior_parts())
    generation={"Z":(z,18,"zTiny","z4"),"A":(a,2,"aTiny","ua"),"B":(b,2,"bTiny","ub"),"P":(p,72,"pTiny","p72")}
    ns=NS+".Phase4ASource"
    for name,(poly,den,tiny,real) in generation.items():
        gs=defaultdict(dict)
        for (m,r,u,v,unused,y,z_,e),c in poly.items():
            assert unused==0 and (c*den).denominator==1
            gs[-r,-m][e,z_,y,v,u]=int(c*den)
        out=["import Phase4AHorner",f"namespace {ns}","set_option maxRecDepth 10000"]
        pieces=[]
        for i,((r,m),points) in enumerate(sorted(gs.items())):
            atom=f"tree{name}{i}"
            out.append(f"def {atom} : Phase4AHorner := {represent(points,4)}")
            pieces.append(f"({m},{r},{atom})")
        out += [f"def tree{name} : List (Nat × Nat × Phase4AHorner) := ["+",".join(pieces)+"]",f"end {ns}"]
        (HERE/f"Phase4ATree{name}.lean").write_text("\n".join(out)+"\n")
        out=["import SlicedFactors",f"import Phase4ATree{name}",f"namespace {ns}","set_option maxHeartbeats 0","set_option maxRecDepth 20000"]
        # Use the integer Kronecker axes directly. Inner slots are epsilon, Lq,
        # Lbeta, exp(-epsilon q) and exp(-epsilon beta).
        for i,_ in enumerate(sorted(gs)):
            out.append(f"theorem tree{name}{i}_packed : (tree{name}{i}.eval (fun j => (2:ℤ)^(44*([1,15,165,3135,31350][j.val]?.getD 0))) == _root_.Phase4A.{tiny}{i}Part0) = true := by decide +kernel")
        out.append(f"end {ns}")
        (HERE/f"Phase4ATree{name}Packed.lean").write_text("\n".join(out)+"\n")
        out=["import Phase4AFactorSound",f"import Phase4ATree{name}",f"namespace {ns}",
             "noncomputable section","set_option maxHeartbeats 0","set_option maxRecDepth 20000"]
        defs=", ".join(f"tree{name}{i}" for i in range(len(gs)))
        out += [f"theorem tree{name}_value (X Y U V b q e : ℝ) :",
                f"    (tree{name}.map (fun (m,r,t) => t.eval ![e,q,b,V,U] * X^m * Y^r)).sum = {real} X Y U V b q e := by",
                f"  simp only [tree{name},{defs},Phase4AHorner.eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]",
                f"  norm_num [ua,ub,dua,dub,ddub,z4,p72] <;> ring",
                "end",f"end {ns}"]
        (HERE/f"Phase4ATree{name}Value.lean").write_text("\n".join(out)+"\n")
if __name__=='__main__': main()
