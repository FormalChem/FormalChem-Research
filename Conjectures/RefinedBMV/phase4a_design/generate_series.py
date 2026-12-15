from collections import defaultdict
from functools import lru_cache
from math import comb, factorial, lcm
from pathlib import Path
import argparse
import json
import time

from flint import fmpz, fmpz_poly
from finite_form import interior_parts, multiply, substitute_la

HERE=Path(__file__).resolve().parent
OUT=HERE/".olean_bench"


def axis(label,shift,limit,d):
    """Exact [t^k e^j], scaled by limit!, for the axis t=actual variable/3."""
    m,u,h=label
    total=factorial(limit)
    powers=[(3*shift+m)**i for i in range(limit+1)]
    moments=[sum((-1)**(h-i)*comb(h,i)*(u+i)**(j+h) for i in range(h+1))
             *(-1)**j*3**(j+h) for j in range(d+1)]
    return [fmpz_poly([total//factorial(k)*comb(k,h+j)*powers[k-h-j]*moments[j]
                       for j in range(min(d,k-h)+1)]) for k in range(limit+1)]


def sparse_series(part,A,K,d,reverse=False):
    den=lcm(*(c.denominator for c in part.values()))
    bases={}
    groups={}
    shifts=[fmpz_poly([0]*j+[1]) for j in range(d+1)]
    for (m,r,u,v,_,y,z,e),c in part.items():
        if e>d:
            continue
        label,symbol=(m,u,y),(r,v,z)
        if reverse:
            label,symbol=symbol,label
        if label not in bases:
            bases[label]=axis(label,A,K,d)
        if symbol not in groups:
            groups[symbol]=[fmpz_poly() for _ in range(K+1)]
        for k,jet in enumerate(bases[label]):
            groups[symbol][k]+=jet*int(c*den)*shifts[e]
    return groups,den


def irepr(value):
    value=int(value)
    return f"(-0x{-value:x})" if value<0 else f"0x{value:x}"


def write_packed(label, points, bits, definitions):
    """Use balanced concatenation, keeping each literal at most eight digits."""
    def node(ps):
        lo, hi=ps[0][0],ps[-1][0]
        if len(ps) == 1:
            return irepr(ps[0][1]),lo
        digit_bits=sum(abs(c).bit_length() for _,c in ps)
        if hi-lo<8 and 2*digit_bits >= bits*(hi-lo+1):
            return irepr(sum(c<<(bits*(i-lo)) for i,c in ps)),lo
        split=len(ps)//2
        lo_s,lo_i=node(ps[:split])
        hi_s,hi_i=node(ps[split:])
        return f"({lo_s} + shift {hi_s} {bits*(hi_i-lo_i)})",lo_i
    if not points:
        return "0"
    ps=sorted(points.items())
    parts=[]
    for i in range(0,len(ps),128):
        c, lo=node(ps[i:i+128])
        name=f"{label}Block{i//128}"
        definitions.append(f"def {name} : Int := {c}")
        parts.append((name,lo))
    while len(parts)>1:
        nxt=[]
        for i in range(0,len(parts),2):
            if i+1==len(parts):
                nxt.append(parts[i])
            else:
                a,lo=parts[i]
                b,hi=parts[i+1]
                nxt.append((f"({a} + shift {b} {bits*(hi-lo)})",lo))
        parts=nxt
    value,lo=parts[0]
    definitions.append(f"def {label} : Int := shift {value} {bits*lo}")
    return label


def points_from_polys(rows,d):
    return {k*(2*d+1)+j:int(c) for k,row in enumerate(rows)
            for j,c in enumerate(row.coeffs()[:d+1]) if c}


@lru_cache(maxsize=24)
def digit_params(bits, slots):
    width = bits//8
    half = 1 << (bits-1)
    bias = int.from_bytes(half.to_bytes(width,"little")*slots,"little")
    return width, half, bias, (1 << (bits*slots))-1


def drop_int(v, bits, d, K):
    slots=(K+1)*(2*d+1)
    width,half,bias,mask=digit_params(bits,slots)
    raw=((int(v)+bias)&mask).to_bytes(slots*width,"little")
    for k in range(K+1):
        base=k*(2*d+1)*width
        yield fmpz_poly([int.from_bytes(raw[i:i+width],"little")-half
                         for i in range(base,base+(d+1)*width,width)])


def as_int(points,bits):
    # Sparse signed digit packing in linear time via disjoint byte lanes.
    width=bits//8
    length=(max(points,default=0)+1)*width
    p,n=bytearray(length),bytearray(length)
    for i,c in points.items():
        target=p if c>0 else n
        target[i*width:(i+1)*width]=abs(c).to_bytes(width,"little")
    return fmpz(int.from_bytes(p,"little"))-fmpz(int.from_bytes(n,"little"))


def symbolic_bench(K,d,A=21,reverse=False,merged=False):
    _,ua,ub,z,p=map(substitute_la,interior_parts())
    out=["import FactoredSeries","namespace Phase4A","set_option maxRecDepth 20000",
         "set_option maxHeartbeats 0"]
    data=[]
    q4={(0,0,0,0,0,0,4,0):1}
    factors=(("z",z,A//2),("a",ua,A%2),("b",ub,0),("p",p,A//2),("q",q4,A%2))
    if merged:
        factors=(("z",multiply(z,ub),A//2),("a",multiply(ua,ub),A%2),
                 ("p",p,A//2),("q",q4,A%2))
    for name,part,shift in factors:
        groups,den=sparse_series(part,shift,K,d,reverse=reverse)
        labels=sorted(groups)
        polys=[points_from_polys(groups[b],d) for b in labels]
        norm=sum(abs(v) for pts in polys for v in pts.values())
        data.append((name,labels,polys,norm,den))
    nn={name:norm for name,_,_,norm,_ in data}
    bd=factorial(K)
    BND=(max(nn["z"]**2*nn["a"],nn["p"]**2*nn["q"]) if merged
         else max(nn["z"]**2*nn["a"]*nn["b"]**3,nn["p"]**2*nn["q"]*bd**3)) + 1
    bits=(BND.bit_length()+8)//8*8
    print("F2","q" if reverse else "beta",K,d,"digit bits",bits,flush=True)
    out.append(f"def layout : Layout := ⟨{bits},{d},{K+1},1⟩")
    values={}
    starters={}
    for name,labels,polys,_,den in data:
        names=[write_packed(f"input{name}{i}",ps,bits,out) for i,ps in enumerate(polys)]
        out.append(f"def {name} : Array Int := #[{', '.join(names)}]")
        # Bench factors retain symbolic q labels. Their 1D Taylor axis
        # coefficients are exported from the exact moment formula above.
        values[name]=(labels,[as_int(ps,bits) for ps in polys])
        starters[name]=den

    def planned(n,a,b):
        la,va=values[a]
        lb,vb=values[b]
        plan=defaultdict(list)
        for i,(r,v,z) in enumerate(la):
            for j,(s,w,y) in enumerate(lb):
                plan[r+s,v+w,z+y].append((i,j))
        keys=sorted(plan)
        plans=["["+", ".join(f"({i}, {j})" for i,j in plan[key])+"]" for key in keys]
        out.append(f"def plan{n} : Array (List (Nat × Nat)) := #[{', '.join(plans)}]")
        out.append(f"def stage{n} : Array Int := scheduled layout {a} {b} plan{n}")
        vals=[]
        for key in keys:
            x=sum(va[i]*vb[j] for i,j in plan[key])
            vals.append(as_int(points_from_polys(list(drop_int(x,bits,d,K)),d),bits))
        values[n]=(keys,vals)
        return len(keys)

    footer=[]
    stages=(("zz","z","z"),("zza","zz","a"),("bb","b","b"),("bbb","bb","b"),
            ("positive","zza","bbb"),("pp","p","p"),("negative","pp","q"))
    if merged:
        stages=(("zz","z","z"),("positive","zz","a"),("pp","p","p"),("negative","pp","q"))
    for n,a,b in stages:
        count=planned(n,a,b)
        # Each proved packed intermediate is used as a value in the next stage.
        names=[]
        keys,packed=values[n]
        for i,x in enumerate(packed):
            pts=points_from_polys(list(drop_int(x,bits,d,K)),d)
            names.append(write_packed(f"output{n}{i}",pts,bits,out))
        out.append(f"def {n} : Array Int := #[{', '.join(names)}]")
        footer.append((f"Series{n}",f"(stage{n} == {n}) = true"))
        print("F2 stage",n,count,flush=True)
    if not reverse and not merged:
        (OUT/"SeriesData.lean").write_text("\n".join(out)+"\nend Phase4A\n")
    for file,prop in footer if not reverse and not merged else []:
        (OUT/f"{file}.lean").write_text("import SeriesData\nnamespace Phase4A\n"
            "set_option maxRecDepth 20000\nset_option maxHeartbeats 0\n"
            f"theorem kernel{file} : {prop} := by decide +kernel\nend Phase4A\n")
    result={"K":K,"jet":d,"bits":bits,"factors":{},"modules":[m for m,_ in footer]}
    for name,(labels,packed) in values.items():
        result["factors"][name]=[[list(label),points_from_polys(list(drop_int(x,bits,d,K)),d)]
                                 for label,x in zip(labels,packed)]
    filename=("merged_" if merged else "")+("q_" if reverse else "")+"series_exact_inputs.json"
    (OUT/filename).write_text(json.dumps(result,separators=(",",":"))+"\n")


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--k",type=int,default=27)
    p.add_argument("--degree",type=int,default=16)
    p.add_argument("--reverse",action="store_true")
    p.add_argument("--merged",action="store_true")
    a=p.parse_args()
    symbolic_bench(a.k,a.degree,A=4 if a.reverse else 21,reverse=a.reverse,merged=a.merged)


if __name__=="__main__":
    main()
