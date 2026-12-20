from collections import defaultdict
from math import factorial
from pathlib import Path
import argparse
import json

from flint import fmpz_mat
from generate_series import axis, as_int, digit_params, sparse_series, points_from_polys
from finite_form import interior_parts, multiply, substitute_la

HERE=Path(__file__).resolve().parent
OUT=HERE/".olean_bench"


def declared(name, points, bits, out):
    entries=",".join(f"{i}:{c}" for i,c in sorted(points.items()) if c)
    value=f'packedFixture {bits} "{entries}"' if entries else "0"
    out.append(f"noncomputable def {name} : Int := {value}")
    return name


def project(v,bits,indices):
    width,half,bias,mask=digit_params(bits,indices[-1]+1)
    raw=((int(v)+bias)&mask).to_bytes((indices[-1]+1)*width,"little")
    return {i:c for i in indices if (c:=int.from_bytes(raw[i*width:(i+1)*width],"little")-half)}


def powers(x,limit):
    return [x**j for j in range(limit+1)]


def seed(trace,L,prec,shifts=None,majorant=False):
    K,d=trace["K"],trace["jet"]
    h,g=factorial(K),factorial(L)
    qstr=(2*d+1)
    data={}
    if shifts is None:
        shifts={"z":2,"a":0,"b":0,"p":2,"q":0}
    for name,shift in shifts.items():
        factors=trace["factors"][name]
        disp=[[{j:v for j in range(d+1) if (v:=pts.get(str(k*qstr+j),0))}
               for label,pts in factors] for k in range(K+1)]
        local=[axis(label,shift,L,d) for label,_ in factors]
        loc_points=[[{j:int(c) for j,c in enumerate(row.coeffs()[:d+1]) if c}
                     for row in values] for values in local]
        m0=max(sum(abs(x) for x in cell.values()) for row in disp for cell in row)
        m1=max(sum(abs(x) for x in cell.values()) for row in loc_points for cell in row)
        refbits=(int(m0*m1*len(factors)).bit_length()+8)//8*8
        if not m0 or not m1:
            raise ArithmeticError("empty input factor")
        bm=fmpz_mat([[as_int(cell,refbits) for cell in row] for row in disp])
        qm=fmpz_mat([[as_int(cell,refbits) for cell in row] for row in loc_points])
        mat=bm*qm
        width,half,bias,mask=digit_params(refbits,qstr)
        num_beta=powers(K,K)
        den_beta=powers(63,K)
        num_q=powers(L,L)
        den_q=powers(12,L)
        den_e=powers(22,d)
        rows=[]
        for k in range(K+1):
            row={}
            for l in range(L+1):
                pack=int(mat[k,l])
                raw=((pack+bias)&mask).to_bytes(qstr*width,"little")
                num=(1<<prec)*num_beta[k]*num_q[l]
                den=h*g*den_beta[k]*den_q[l]
                for j in range(d+1):
                    coeff=int.from_bytes(raw[j*width:(j+1)*width],"little")-half
                    if majorant:
                        coeff*=(-1)**j
                        assert coeff>=0
                    result=coeff*num//(den*den_e[j])
                    if result:
                        row[l*qstr+j]=result
            rows.append(row)
        data[name]=rows
    return data


def gen(L,prec,merged=False,degree=None):
    trace=json.loads((OUT/"series_exact_inputs.json").read_text())
    K,d=trace["K"],trace["jet"] if degree is None else degree
    assert merged or degree is None
    trace["jet"]=d
    if merged:
        _,ua,ub,z,p=map(substitute_la,interior_parts())
        data={}
        for name,part,shift in (("z",multiply(z,ub),10),("a",multiply(ua,ub),1),("p",p,10),
                                ("q",{(0,0,0,0,0,0,4,0):1},1)):
            series,den=sparse_series(part,shift,K,d)
            assert den=={"z":36,"a":4,"p":72,"q":1}[name]
            data[name]=[(label,{str(i):c for i,c in points_from_polys(row,d).items()})
                        for label,row in sorted(series.items())]
        trace["factors"]=data
        ds=seed(trace,L,prec,shifts={"z":2,"a":0,"p":2,"q":0})
    else:
        ds=seed(trace,L,prec)
    stride=2*d+1
    plane=stride*(2*L+1)
    S=1<<prec
    norm={name:sum(abs(c) for row in rows for c in row.values()) for name,rows in ds.items()}
    if merged:
        bound=norm["z"]**2*norm["a"] + norm["p"]**2*norm["q"]
    else:
        bound=norm["z"]**2*norm["a"]*norm["b"]**3 + norm["p"]**2*norm["q"]*S**3
    bits=(bound.bit_length()+8)//8*8
    prefix=("MergedBox" if degree is None else f"MergedD{degree}Box") if merged else "DyadicBox"
    ns=f"Phase4A.{prefix}" if degree is not None else ("Phase4A.Merged" if merged else "Phase4A.Dyadic")
    package=prefix+"Data"
    src=["import FactoredSeries","import PackedLiteral",f"namespace {ns}",
         "set_option maxRecDepth 20000","set_option maxHeartbeats 0",
         f"def layout : Layout := ⟨{bits},{d},{K+1},{L+1}⟩",
         f"def balance : Nat := 2^{3*prec}"]
    vals={}
    for name,rows in ds.items():
        arr=[declared(f"{name}At{k}",row,bits,src) for k,row in enumerate(rows)]
        src.append(f"noncomputable def rows{name} : Array Int := #[{', '.join(arr)}]")
        src.append(f"noncomputable def box{name} : Int := "
                   f"(List.range {K+1}).foldl (fun s k => s+shift (get rows{name} k) ({bits*plane}*k)) 0")
        points={k*plane+i:c for k,row in enumerate(rows) for i,c in row.items()}
        vals[name]=as_int(points,bits)
    (OUT/f"{package}.lean").write_text("\n".join(src)+f"\nend {ns}\n")
    indices=[k*plane+l*stride+j for k in range(K+1) for l in range(L+1) for j in range(d+1)]

    def mul(x,y):
        return as_int(project(x*y,bits,indices),bits)

    z,a,p,q=[vals[n] for n in ("z","a","p","q")]
    if merged:
        val=mul(mul(z,z),a)-mul(mul(p,p),q)
    else:
        b=vals["b"]
        cube=mul(mul(b,b),b)
        val=mul(mul(mul(z,z),a),cube)-S**3*mul(mul(p,p),q)
    cert=json.loads((HERE/"certificate_exact.json").read_text())
    picked=[(k,l) for k in range(18,K+1) for l in cert["box_rows"][str(k)] if l<=L]
    selected_points=[k*plane+l*stride+j for k,l in picked for j in range(d+1)]
    exact=project(val,bits,selected_points)
    src=[f"import {package}",f"namespace {ns}","set_option maxHeartbeats 0",
         "set_option maxRecDepth 20000"]
    expected_rows=defaultdict(dict)
    for key,c in exact.items():
        k,j=divmod(key,plane)
        expected_rows[k][j]=c
    names=[declared(f"expected{k}",expected_rows[k],bits,src) for k in range(18,K+1)]
    src.append(f"noncomputable def expected : Int := "
               + " + ".join(f"shift {name} {k*plane*bits}" for k,name in enumerate(names,18)))
    windows=[]
    for k in range(18,K+1):
        cols=[l for i,l in picked if i==k]
        lo=prev=cols[0]
        for l in cols[1:]+[L+2]:
            if l != prev+1:
                windows.append((k,lo,prev-lo+1))
                lo=l
            prev=l
    mask_terms=[f"((jetMask * ones colBase {n}) <<< {bits*(k*plane+lo*stride)})" for k,lo,n in windows]
    slots=selected_points[-1]+1
    src.append(f"""def selected (x : Int) : Int :=
  let colBase : Nat := 1 <<< {bits*stride}
  let jetMask : Nat := (1 <<< {bits*(d+1)})-1
  let mask : Nat := {' + '.join(mask_terms)}
  let bias : Nat := (1 <<< {bits-1}) * ones (1 <<< {bits}) {slots}
  let lifted := ((x + (bias : Int)) % ((1 <<< {bits*slots} : Nat) : Int)).toNat
  ((lifted &&& mask) : Int) - ((bias &&& mask) : Int)""")
    (OUT/f"{prefix}Expected.lean").write_text("\n".join(src)+f"\nend {ns}\n")
    if merged:
        checks=(("Hybrid","boxProduct3 layout boxz boxa boxp boxq"),
                ("Rows","combine (boxRowsProduct3 layout rowsz rowsa rowsp rowsq)"))
    else:
        checks=(("Hybrid","boxProduct layout boxz boxa boxb boxp boxq balance"),
                ("Rows","combine (boxRowProduct layout rowsz rowsa rowsb rowsp rowsq balance)"))
    for name,expr in checks:
        extra=(f"def combine (xs : Array Int) : Int := (List.range {K+1}).foldl "
               f"(fun s k => s+shift (get xs k) ({bits*plane}*k)) 0") if name=="Rows" else ""
        (OUT/f"{prefix}{name}.lean").write_text(f"""import {prefix}Expected
namespace {ns}
set_option maxRecDepth 20000
set_option maxHeartbeats 0
{extra}
theorem check{name} : (selected ({expr}) == expected) = true := by decide +kernel
end {ns}
""")
    print("merged box" if merged else "dyadic box",len(picked),"K",K,"L",L,"degree",d,"precision",prec,"digit bits",bits,flush=True)
    (OUT/f"{prefix}_sample.json").write_text(json.dumps(
        dict(rows=[18,K],max_L=L,jet_degree=d,input_bits=prec,packed_bits=bits,pairs=picked),
        separators=(",",":"))+"\n")


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--l",type=int,default=80)
    ap.add_argument("--bits",type=int,default=96)
    ap.add_argument("--merged",action="store_true")
    ap.add_argument("--degree",type=int)
    a=ap.parse_args()
    gen(a.l,a.bits,a.merged,a.degree)
