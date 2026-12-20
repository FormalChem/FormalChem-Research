from math import comb, factorial
from pathlib import Path
import argparse
import json
from collections import defaultdict

from flint import fmpz_mat
from finite_form import interior_square
from generate_series import as_int, axis, digit_params
from generate_dyadic_box import declared

HERE=Path(__file__).resolve().parent
OUT=HERE/".olean_bench"


def exact_rows(orders,d):
    poly=interior_square()
    b=sorted({(m,u,y) for m,r,u,v,_,y,z,e in poly})
    q=sorted({(r,v,z) for m,r,u,v,_,y,z,e in poly})
    block=defaultdict(dict)
    for (m,r,u,v,_,y,z,e),c in poly.items():
        block[(m,u,y),(r,v,z)][e]=int(c*5184)
    K=orders[-1]
    def at(label,k):
        m,u,degree=label
        normal=factorial(K)//factorial(k)
        out={}
        for j in range(min(d,k-degree)+1):
            h=degree+j
            moment=sum((-1)**(degree-i)*comb(degree,i)*(u+i)**h for i in range(degree+1))
            c=normal*comb(k,h)*(60+m)**(k-h)*(-1)**j*3**h*moment
            if c:
                out[j]=c
        return out
    cells=[[at(label,k) for label in b] for k in orders]
    bn=max(sum(abs(c) for c in cell.values()) for row in cells for cell in row)
    cn=max(sum(abs(c) for c in entry.values()) for entry in block.values())
    radix=(int(bn*cn*len(b)).bit_length()+8)//8*8
    result=fmpz_mat([[as_int(v,radix) for v in row] for row in cells])*fmpz_mat(
        [[as_int(block.get((x,y),{}),radix) for y in q] for x in b])
    width,half,bias,mask=digit_params(radix,d+1)
    rows=[]
    for i,k in enumerate(orders):
        row=[]
        for j in range(len(q)):
            raw=((int(result[i,j])+bias)&mask).to_bytes((d+1)*width,"little")
            row.append({jj:c for jj in range(d+1)
                        if (c:=int.from_bytes(raw[jj*width:(jj+1)*width],"little")-half)})
        rows.append(row)
    return q,rows


def main(L, high=False):
    trace=json.loads((OUT/"series_exact_inputs.json").read_text())
    K,d=trace["K"],trace["jet"]
    stride=2*d+1
    h=factorial(K)
    pos,neg=({tuple(label):{int(k):c for k,c in pts.items()} for label,pts in trace["factors"][n]}
             for n in ("positive","negative"))
    labels=sorted(pos.keys()|neg.keys())
    order=list(range(18,K+1))
    beta=[]
    for k in order:
        row=[]
        for label in labels:
            cell={j:pos.get(label,{}).get(k*stride+j,0)-h**3*neg.get(label,{}).get(k*stride+j,0)
                  for j in range(d+1)}
            row.append({j:c for j,c in cell.items() if c})
        beta.append(row)
    prefix="F2HighBox" if high else "F2Box"
    namespace="Phase4A.HighBoxFromSymbols" if high else "Phase4A.BoxFromSymbols"
    certificate=json.loads((HERE/("certificate_tight_strips.json" if high else "certificate_exact.json")).read_text())
    if high:
        order=sorted(map(int,certificate["box_rows"]))[-5:]
        L=max(max(certificate["box_rows"][str(k)]) for k in order)
        labels,beta=exact_rows(order,d)
    gap=[[{j:int(c) for j,c in enumerate(poly.coeffs()[:d+1]) if c}
          for poly in axis(label,4,L,d)] for label in labels]
    norm_b=max(sum(abs(c) for c in cell.values()) for row in beta for cell in row)
    norm_q=max(sum(abs(c) for c in cell.values()) for row in gap for cell in row)
    bound=norm_b*norm_q*len(labels)
    bits=(bound.bit_length()+8)//8*8
    mat=fmpz_mat([[as_int(cell,bits) for cell in row] for row in beta])*fmpz_mat(
                [[as_int(cell,bits) for cell in row] for row in gap])
    width,half,bias,mask=digit_params(bits,stride)
    out=["import FactoredSeries","import PackedLiteral",f"namespace {namespace}",
         "set_option maxRecDepth 20000","set_option maxHeartbeats 0",
         f"def layout : Layout := ⟨{bits}, {d}, 1, {L+1}⟩"]
    names=[]
    for i,row in enumerate(gap):
        pts={l*stride+j:c for l,cell in enumerate(row) for j,c in cell.items()}
        names.append(declared(f"gap{i}",pts,bits,out))
    out.append(f"noncomputable def gap : Array Int := #[{', '.join(names)}]")
    count=0
    comparisons=[]
    for k,row in zip(order,beta):
        values=[declared(f"b{k}At{i}",cell,bits,out) if cell else "0"
                for i,cell in enumerate(row)]
        pairs=[f"({x}, {name})" for x,name in zip(values,names) if x!="0"]
        out.append(f"noncomputable def beta{k} : List (Int × Int) := [{', '.join(pairs)}]")
        want={}
        cols=[l for l in certificate["box_rows"][str(k)] if l<=L]
        for l in cols:
            v=int(mat[k-order[0],l])
            raw=((v+bias)&mask).to_bytes(width*stride,"little")
            for j in range(d+1):
                want[l*stride+j]=int.from_bytes(raw[j*width:(j+1)*width],"little")-half
        expected=declared(f"wanted{k}",want,bits,out)
        colmask={}
        for l in cols:
            for j in range(d+1):
                colmask[l*stride+j]=(1<<bits)-1
        mask_name=declared(f"mask{k}",colmask,bits,out)
        comparisons.append((k,expected,mask_name))
        count+=len(cols)
    out.append(f"""def select (x m : Int) : Int :=
  let bias : Nat := (1 <<< {bits-1}) * onesPow2 {bits} {stride*(L+1)}
  (signedMask (x + (bias : Int)) m.toNat : Int) - ((bias &&& m.toNat) : Int)""")
    (OUT/f"{prefix}Data.lean").write_text("\n".join(out)+f"\nend {namespace}\n")
    step=2 if high else 5
    for part in range((len(order)+step-1)//step):
        check=[f"import {prefix}Data",f"namespace {namespace}","set_option maxRecDepth 20000",
               "set_option maxHeartbeats 0"]
        for k,w,m in comparisons[part*step:(part+1)*step]:
            check.append(f"theorem check{k} : (select (boxRowsClip layout "
                         f"(beta{k}.foldl (fun s (x,y) => s+x*y) 0)) "
                         f"{m} == {w}) = true := by decide +kernel")
        (OUT/f"{prefix}Part{part}.lean").write_text("\n".join(check)+f"\nend {namespace}\n")
    print("F2 evaluated box",count,"pairs","orders",order,"max L",L,
          "q labels",len(labels),"bits",bits,flush=True)
    (OUT/f"{prefix}_manifest.json").write_text(json.dumps(
        dict(pairs=count,orders=order,max_L=L,labels=len(labels),bits=bits))+"\n")


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--l",type=int,default=80)
    p.add_argument("--high",action="store_true")
    a=p.parse_args()
    main(a.l,a.high)
