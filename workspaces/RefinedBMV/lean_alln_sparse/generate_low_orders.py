from collections import defaultdict
from math import lcm
from generate_terms import HERE, NS, interior_square
from interior_taylor import rate_polynomials

def intval(n):
    return f"0x{n:x}" if n>=0 else f"(-0x{-n:x})"

def main():
    p=interior_square()
    den=lcm(*(v.denominator for v in p.values()))
    assert 5184%den==0
    rate=rate_polynomials(p)
    packed=defaultdict(int)
    vectors=defaultdict(dict)
    radix=2**384
    for (m,r,u,v,h),c in rate.items():
        coefficient=5184//den*c
        vectors[m,u,r,v][h]=coefficient
        packed[m,u,r,v] += coefficient<<(384*h)
    b=sorted({(m,u) for m,u,r,v in packed})
    q=sorted({(r,v) for m,u,r,v in packed})
    vals_b={(m,u):(60+m)*radix-3*u for m,u in b}
    vals_q={(r,v):(12+r)*radix-3*v for r,v in q}
    l1=(5184//den)*sum(map(abs,rate.values()))
    max_rate=max(max(abs(60+m)+3*u for m,u in b),max(abs(12+r)+3*v for r,v in q))
    assert l1*max_rate**30 < radix//2
    out=["import Phase4ALowOrders",f"namespace {NS}.LowOrders","set_option maxHeartbeats 0"]
    for i,(m,u) in enumerate(b):
        out.append(f"def b{i} : Rate := ⟨{60+m},{-3*u}⟩")
    for i,(r,v) in enumerate(q):
        out.append(f"def q{i} : Rate := ⟨{12+r},{-3*v}⟩")
    (HERE/"Phase4ALowRates.lean").write_text("\n".join(out+[f"end {NS}.LowOrders"])+"\n")
    cols=defaultdict(list); rows=defaultdict(list)
    for (m,u,r,v),c in sorted(packed.items()):
        i=b.index((m,u)); j=q.index((r,v))
        cols[j].append((i,c));rows[i].append((j,c))
    corners=[(k,l) for k in range(18,26) for l in range(5,31-k)]
    corner_sums={kl:0 for kl in corners}
    ns=NS+".LowOrders"
    header=["import Phase4ALowRates",f"namespace {ns}", "set_option maxHeartbeats 0","set_option maxRecDepth 40000"]
    for shard,start in enumerate(range(0,len(q),5)):
        out=header.copy()
        for j in range(start,min(start+5,len(q))):
            names=[]
            for i,c in cols[j]:
                name=f"c{i}q{j}"
                m,u=b[i];r,v=q[j]
                cs=vectors[m,u,r,v]
                digits="["+",".join(str(cs.get(h,0)) for h in range(max(cs)+1))+"]"
                out.append(f"def {name} : Cell := ⟨b{i},q{j},{digits},{intval(c)}⟩")
                names.append(name)
            out.append(f"def col{j} : List Cell := ["+",".join(names)+"]")
            out.append(f"theorem col{j}_digits : col{j}.all Cell.valid = true := by decide +kernel")
            out.append(f"theorem col{j}_mass : (col{j}.map Cell.mass).sum < 2^60 := by decide +kernel")
            out.append(f"theorem betaVanish{j} : (List.range 18).all (fun k => betaMoment col{j} k == 0) = true := by decide +kernel")
            bsum=[sum(c*vals_b[b[i]]**k for i,c in cols[j]) for k in range(26)]
            assert all(x==0 for x in bsum[:18])
            for k,l in corners:
                corner_sums[k,l]+=bsum[k]*vals_q[q[j]]**l
        (HERE/f"Phase4ALowColumn{shard}.lean").write_text("\n".join(out+["end "+ns])+"\n")
    for shard,start in enumerate(range(0,len(b),16)):
        js=sorted({j//5 for i in range(start,min(start+16,len(b))) for j,c in rows[i]})
        out=[f"import Phase4ALowColumn{j}" for j in js]+header[1:]
        for i in range(start,min(start+16,len(b))):
            out.append(f"def row{i} : List Cell := ["+",".join(f"c{i}q{j}" for j,c in rows[i])+"]")
            out.append(f"theorem gapVanish{i} : (List.range 5).all (fun l => gapMoment row{i} l == 0) = true := by decide +kernel")
            assert all(sum(c*vals_q[q[j]]**l for j,c in rows[i])==0 for l in range(5))
        (HERE/f"Phase4ALowRow{shard}.lean").write_text("\n".join(out+["end "+ns])+"\n")
    assert all(v==0 for v in corner_sums.values()) and len(corners)==36
    # The corner proof first contracts each fixed q frequency at the eight
    # non-axial beta orders. Share these intermediate values across columns.
    for shard,start in enumerate(range(0,len(q),5)):
        out=[f"import Phase4ALowColumn{shard}"]+header[1:]
        for j in range(start,min(start+5,len(q))):
            for k in range(18,26):
                c=sum(v*vals_b[b[i]]**k for i,v in cols[j])
                out.append(f"def col{j}k{k} : Int := {intval(c)}")
                out.append(f"theorem col{j}k{k}_ok : (betaMoment col{j} {k} == col{j}k{k}) = true := by decide +kernel")
        (HERE/f"Phase4ALowProjection{shard}.lean").write_text("\n".join(out+["end "+ns])+"\n")
    out=[f"import Phase4ALowProjection{i}" for i in range((len(q)+4)//5)]+header[1:]
    for k,l in corners:
        # A fold avoids a long left-associated expression during elaboration.
        out.append(f"def corner{k}q{l} : Int := (["+",".join(f"(col{j}k{k},q{j}.atInt radix)" for j in range(len(q)))+
                   f"] : List (Int × Int)).foldl (fun s (c,r) => s+c*r^{l}) 0")
        out.append(f"theorem corner{k}q{l}_ok : (corner{k}q{l} == 0) = true := by decide +kernel")
    (HERE/"Phase4ALowCorners.lean").write_text("\n".join(out+["end "+ns])+"\n")
    print("beta orders 0..17 at",len(q),"gap frequencies; gap orders 0..4 at",len(b),
          "beta frequencies;",len(corners),"corners; digit bound bits",(l1*max_rate**30).bit_length(),
          "rate polynomial entries",len(rate),flush=True)
if __name__=='__main__': main()
