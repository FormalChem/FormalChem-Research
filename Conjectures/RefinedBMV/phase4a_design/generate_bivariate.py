from fractions import Fraction
from math import factorial
from pathlib import Path
import argparse
import json

from flint import fmpz_mat
from generate_series import axis, as_int, irepr, write_packed, digit_params

HERE=Path(__file__).resolve().parent
OUT=HERE/".olean_bench"


def axis_points(label,shift,L,d):
    return {l*(2*d+1)+j:int(c) for l,row in enumerate(axis(label,shift,L,d))
            for j,c in enumerate(row.coeffs()[:d+1]) if c}


def generate(L, certificate):
    trace=json.loads((OUT/"series_exact_inputs.json").read_text())
    K,d=trace["K"],trace["jet"]
    A,B=21,4
    h=factorial(K)
    g=factorial(L)
    labels={}
    for name,factors in trace["factors"].items():
        labels[name]={tuple(lab):{int(k):c for k,c in pts.items()} for lab,pts in factors}
    stride=(2*d+1)
    plane=stride*(2*L+1)
    input_names=[("z",B//2),("a",B%2),("b",0),("p",B//2),("q",B%2)]
    bounds={}
    for name,shift in input_names:
        norm=0
        for label, beta in labels[name].items():
            gap=axis_points(label,shift,L,d) if name!="b" else {0:1}
            norm+=sum(abs(c) for c in beta.values())*sum(abs(c) for c in gap.values())
        bounds[name]=norm
    bnd=(bounds["z"]**2*bounds["a"]*bounds["b"]**3 + bounds["p"]**2*bounds["q"]*h**3)
    bits=(bnd.bit_length()+8)//8*8
    source=["import FactoredSeries","namespace Phase4A","set_option maxRecDepth 20000",
            "set_option maxHeartbeats 0",f"def boxLayout : Layout := ⟨{bits}, {d}, {K+1}, {L+1}⟩",
            f"def balanceBeta : Nat := {irepr(h**3)}"]
    for name,shift in input_names:
        products=[]
        qrows=[]
        for i,(label, beta) in enumerate(labels[name].items()):
            gap=axis_points(label,shift,L,d) if name!="b" else {0:1}
            beta3d={divmod(k,stride)[0]*plane+k%stride:c for k,c in beta.items()}
            a=write_packed(f"var{name}Beta{i}",beta3d,bits,source)
            b=write_packed(f"var{name}Gap{i}",gap,bits,source)
            products.append(f"({a} * {b})")
            sym=write_packed(f"sym{name}Beta{i}",beta,bits,source)
            qrows.append((b,sym))
        source.append(f"def box{name} : Int := boxClip boxLayout ({' + '.join(products)})")
        # The independent row implementation builds source rows by multiplying
        # each small univariate beta jet by its full q row.
        terms=[f"(signedChunk {sym} ({bits*stride}*k) {bits*(d+1)} * {b})"
               for b,sym in qrows]
        source.append(f"def rows{name} : Array Int := (List.range {K+1}).toArray.map "
                      f"fun k => boxRowsClip boxLayout ({' + '.join(terms)})")
    (OUT/"BoxFactoredInputs.lean").write_text("\n".join(source)+"\nend Phase4A\n")

    # Independent contraction: F2's beta coefficients are exact symbolic
    # q polynomials. Evaluate q moments for all columns as one FLINT product.
    pos,neg=labels["positive"],labels["negative"]
    axes=sorted(pos.keys()|neg.keys())
    orders=list(range(18,K+1))
    beta_norm=1
    beta_rows=[]
    for k in orders:
        row=[]
        for label in axes:
            coefficients={j:pos.get(label,{}).get(k*stride+j,0)
                          -h**3*neg.get(label,{}).get(k*stride+j,0) for j in range(d+1)}
            beta_norm=max(beta_norm,sum(abs(c) for c in coefficients.values()))
            row.append(coefficients)
        beta_rows.append(row)
    gap_rows=[]
    gap_norm=1
    for label in axes:
        data=axis(label,B,L,d)
        gap_norm=max(gap_norm,max(sum(abs(int(c)) for c in row.coeffs()) for row in data))
        gap_rows.append([{j:int(c) for j,c in enumerate(row.coeffs()[:d+1]) if c} for row in data])
    refbits=(int(beta_norm*gap_norm*len(axes)).bit_length()+8)//8*8
    beta=fmpz_mat([[as_int(v,refbits) for v in row] for row in beta_rows])
    gap=fmpz_mat([[as_int(v,refbits) for v in row] for row in gap_rows])
    reference=beta*gap
    width,half,bias,mask=digit_params(refbits,stride)
    rows={k:{} for k in orders}
    actual=next(iter(json.loads(Path(certificate).read_text()).values()))["box_rows"]
    picked=[(k,l) for k in orders for l in actual[str(k)] if l<=L]
    mask_points={}
    want={}
    output=["import BoxFactoredInputs","namespace Phase4A","set_option maxRecDepth 20000",
            "set_option maxHeartbeats 0"]
    for k,l in picked:
        packed=int(reference[k-18,l])
        raw=((packed+bias)&mask).to_bytes(stride*width,"little")
        for j in range(d+1):
            c=int.from_bytes(raw[j*width:(j+1)*width],"little")-half
            index=l*stride+j
            rows[k][index]=c*g**2
            mask_points[k*plane+index]=1
            if c:
                want[k*plane+index]=c*g**2
    # The projected equality is a packed coefficient-by-coefficient comparison,
    # with a disjoint bit window for every (k,l,j) in the sample.
    row_ranges=[]
    for k,row in rows.items():
        cols=sorted({j//stride for j in row})
        if not cols:
            continue
        lo=prev=cols[0]
        for l in cols[1:]+[L+2]:
            if l!=prev+1:
                row_ranges.append((k,lo,prev+1-lo))
                lo=l
            prev=l
    expected=write_packed("expectedBox",want,bits,output)
    mask_terms=[f"((jetMask * ones colBase {n}) <<< {bits*(k*plane+lo*stride)})"
                for k,lo,n in row_ranges]
    slots=max(mask_points)+1
    output.append(f"""def boxSelected (x : Int) : Int :=
  let colBase : Nat := 1 <<< {bits*stride}
  let jetMask : Nat := (1 <<< {bits*(d+1)})-1
  let mask : Nat := {' + '.join(mask_terms)}
  let bias : Nat := (1 <<< {bits-1}) * ones (1 <<< {bits}) {slots}
  let lifted := ((x + (bias : Int)) % ((1 <<< {bits*slots} : Nat) : Int)).toNat
  ((lifted &&& mask) : Int) - ((bias &&& mask) : Int)""")
    (OUT/"BoxFactoredExpected.lean").write_text("\n".join(output)+"\nend Phase4A\n")
    for mode,expr in [("Hybrid",
          "boxProduct boxLayout boxz boxa boxb boxp boxq balanceBeta"),
          ("PackedRows",
           "castRows (boxRowProduct boxLayout rowsz rowsa rowsb rowsp rowsq balanceBeta)")]:
        lines=["import BoxFactoredExpected","namespace Phase4A","set_option maxRecDepth 20000",
               "set_option maxHeartbeats 0"]
        if mode=="PackedRows":
            lines.append(f"def castRows (xs : Array Int) : Int := "
                         f"(List.range {K+1}).foldl (fun s k => s+shift (get xs k) ({bits*plane}*k)) 0")
        lines.append(f"theorem check{mode} : (boxSelected ({expr}) == {expected}) = true := by decide +kernel")
        (OUT/f"Box{mode}.lean").write_text("\n".join(lines)+"\nend Phase4A\n")
    print("box sample",len(picked),"rows",orders,"max L",L,"digit bits",bits,flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--l",type=int,default=80)
    p.add_argument("--certificate",default=str(HERE/"certificate22.json"))
    args=p.parse_args()
    generate(args.l,args.certificate)
