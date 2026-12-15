from fractions import Fraction
from pathlib import Path
import json

from finite_form import interior_square
from interior_taylor import axis_bound
from taylor_certificate import (Packing, axis_jets, bernstein_bounds, bernstein_controls, ceil_div,
                                coefficient_table, power_bounds, q_chart, row_matrices, table_matrices)
from generate_dyadic_box import declared, OUT, HERE


def rows(poly,fixed_shift,tail_shift,anchor,N,orders,records,reverse):
    bases,targets,entries,e=coefficient_table(poly,N,reverse)
    d=32
    scale=2**96
    jets=list(axis_jets(bases,fixed_shift,N,orders,d,2**192))
    bound=max(sum(map(abs,entry)) for entry in entries.values())*len(bases)*max(
        jet.mass for row in jets for jet in row)
    packing=Packing(bound)
    packed,_,errors=row_matrices(jets,packing)
    table,mass=table_matrices(bases,targets,entries,packing)
    truncated,uncertainty=packed*table,errors*mass
    for i,k in enumerate(orders):
        cutoff,charge,method,*_=records[str(k)]
        vals=[packing.unpack(truncated[i,j],d+e+1) for j in range(len(targets))]
        if method=="coupled_bernstein":
            controls=[[t-int(uncertainty[i,j]) for t in bernstein_controls(v)[0]]
                      for j,v in enumerate(vals)]
        else:
            f={"power_bounds":power_bounds,"bernstein_bounds":bernstein_bounds}[method]
            controls=[[f(v)[0]-int(uncertainty[i,j])] for j,v in enumerate(vals)]
        leader=controls[targets.index(anchor)]
        data=[]
        total=[0]*len(leader)
        for basis,row in zip(targets,controls):
            if min(row)>=0:
                continue
            ratio=axis_bound(cutoff,Fraction(1,N),tail_shift,anchor,basis)
            assert ratio is not None
            weight=ceil_div(ratio.numerator*scale,ratio.denominator)
            coeff=[max(-x,0) for x in row]
            total=[a+b*weight for a,b in zip(total,coeff)]
            data.append((basis,weight,coeff))
        assert all(n<d*scale for n,d in zip(total,leader))
        assert max(ceil_div(10**6*n,d*scale) for n,d in zip(total,leader))==charge
        yield k,cutoff,leader,data


def main():
    c=json.loads((HERE/"certificate_tight_strips.json").read_text())
    p=interior_square()
    for name,rev,p0,first,anchor in (("Beta",False,q_chart(p),18,(0,0,6)),
                                     ("Gap",True,p,5,(-2,0,8))):
        fixed,tail=(c["B"],c["A"]) if rev else (c["A"],c["B"])
        key="q_strip" if rev else "beta_strip"
        module=f"CoupledStrip{name}"
        namespace=f"Phase4A.{module}"
        out=["import SharedAxis","import PackedLiteral",f"namespace {namespace}",
             "set_option maxRecDepth 20000","set_option maxHeartbeats 0",
             """def below (rows : List (Int × Int)) (capacity : Int) (bits n : Nat) : Bool :=
  let total := rows.foldl (fun val (row,ratio) => val + row * ratio) 0
  let leaders := capacity - total - (onesPow2 bits n : Int)
  let mask := (1 <<< (bits-1)) * onesPow2 bits n
  leaders >= 0 && leaders.toNat &&& mask == 0"""]
        counts=[]
        for k,l,leader,data in rows(p0,fixed,tail,anchor,c["N0"],range(first,first+10),c[key],rev):
            upper=max(max(leader)*2**96,max(sum(entry[1]*abs(entry[2][j]) for entry in data)
                                                  for j in range(len(leader))))
            bits=(upper.bit_length()+8)//8*8
            leader_name=declared(f"leader{k}",{i:v*2**96 for i,v in enumerate(leader)},bits,out)
            seq=[]
            for i,(_,w,coeff) in enumerate(data):
                point=declared(f"charges{k}At{i}",dict(enumerate(coeff)),bits,out)
                seq.append(f"({point}, {w})")
            out.append(f"noncomputable def rows{k} : List (Int × Int) := [{', '.join(seq)}]")
            out.append(f"theorem row{k} : below rows{k} {leader_name} {bits} {len(leader)} = true"
                       " := by decide +kernel")
            counts.append([k,l,len(leader),len(data)])
        (OUT/f"{module}.lean").write_text("\n".join(out)+f"\nend {namespace}\n")
        print(module,counts,flush=True)


if __name__=="__main__":
    main()
