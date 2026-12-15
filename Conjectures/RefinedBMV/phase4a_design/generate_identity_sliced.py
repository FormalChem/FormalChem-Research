from collections import defaultdict
from pathlib import Path

from finite_form import interior_parts, interior_square, multiply, substitute_la
from generate_identity import data_defs, offset, WIDTHS, BITS

OUT = Path(__file__).resolve().parent / ".olean_bench"


def groups(p):
    result = defaultdict(dict)
    inner_volume = 1
    for width in WIDTHS[:-1]:
        inner_volume *= width
    for key,value in p.items():
        r,i = offset(key)
        m,j = divmod(i,inner_volume)
        assert j not in result[r,m]
        result[r,m][j] = value
    return result


def emit(name,p,scale):
    out = []
    keys = sorted(groups(p).items())
    for index, ((r,m), points) in enumerate(keys):
        data = {}
        for position,value in points.items():
            c = value*scale
            assert c.denominator==1
            data[position]=int(c)
        out.append(data_defs(f"{name}{index}Part", {0:data},word_slots=48).rsplit("\n",1)[0])
    out.append(f"def {name} : List (Nat × Nat × Int) := ["
               + ", ".join(f"({m}, {r}, {name}{i}Part0)" for i,((r,m),_) in enumerate(keys)) + "]")
    return "\n".join(out)


def main():
    _,a,b,z,p=map(substitute_la,interior_parts())
    z2a=multiply(z,z,a)
    b3=multiply(b,b,b)
    out=["import PackedIdentity","namespace Phase4A","set_option maxRecDepth 20000",
         "set_option maxHeartbeats 0"]
    for name,poly,scale in (("zTiny",z,18),("aTiny",a,2),("bTiny",b,2),
                            ("z2a",z2a,18**2*2),("b3",b3,8),("pTiny",p,72)):
        out.append(emit(name,poly,scale))
    out.append(f"def gap4 : Int := shift 1 {BITS*4*WIDTHS[0]}")
    for name,poly in (("verifyZ2a",z2a),("verifyB3",b3)):
        # Generate product support including all potentially nonzero slices.
        # Prove each intermediate from the smaller factors directly.
        small=[z,z,a] if name=="verifyZ2a" else [b,b,b]
        raw_groups={tuple(map(sum,zip(x,y,w))) for x in groups(small[0]) for y in groups(small[1])
                    for w in groups(small[2])}
        name_short="z2a" if name=="verifyZ2a" else "b3"
        lookup={key:f"{name_short}{i}Part0" for i,key in enumerate(sorted(groups(poly)))}
        factor1, factor2 = ("zTiny","aTiny") if name=="verifyZ2a" else ("bTiny","bTiny")
        group1=sorted({(r+s,m+k) for r,m in groups(small[0]) for s,k in groups(small[1])})
        for i,(r,m) in enumerate(group1):
            out.append(f"def {name_short}Pair{i} : Int := insertGroups {factor1} {factor1} {m} {r}")
        pairarray=", ".join(f"({m}, {r}, {name_short}Pair{i})" for i,(r,m) in enumerate(group1))
        out.append(f"def {name_short}Pairs : List (Nat × Nat × Int) := [{pairarray}]")
        for r,m in sorted(raw_groups):
            target=lookup.get((r,m),"0")
            out.append(f"theorem {name}R{r}M{m} : "
                       f"(insertGroups {name_short}Pairs {factor2} {m} {r} == {target}) = true "
                       ":= by decide +kernel")
    (OUT/"SlicedFactors.lean").write_text("\n".join(out)+"\nend Phase4A\n")
    target=groups(interior_square())
    support={(r+s,m+k) for r,m in groups(z2a) for s,k in groups(b3)}
    support|={(r+s,m+k) for r,m in groups(p) for s,k in groups(p)}
    assert set(target)<=support
    for r in sorted({r for r,_ in support}):
        namespace="Phase4A"
        out=["import SlicedFactors",f"namespace {namespace}","set_option maxRecDepth 20000",
             "set_option maxHeartbeats 0"]
        for m in sorted(m for rr,m in support if rr==r):
            data={i:int(c*5184) for i,c in target.get((r,m),{}).items()}
            if data:
                symbol=f"tableR{r}M{m}Part"
                out.append(data_defs(symbol,{0:data},word_slots=48).rsplit("\n",1)[0])
                name=symbol+"0"
            else:
                name="0"
            out.append(f"theorem matchR{r}M{m} : (sourceSlice z2a b3 pTiny gap4 {m} {r} == {name}) = true "
                       ":= by decide +kernel")
        footer=f"end {namespace}"
        (OUT/f"SlicedR{r}.lean").write_text("\n".join(out+[footer])+"\n")
        if 3<=r<=6:
            batch=[]
            part=0
            for line in out[4:]:
                batch.append(line)
                if sum(x.startswith("theorem match") for x in batch)==4:
                    (OUT/f"SlicedR{r}Part{part}.lean").write_text("\n".join(out[:4]+batch+[footer])+"\n")
                    batch=[]
                    part+=1
            if batch:
                (OUT/f"SlicedR{r}Part{part}.lean").write_text("\n".join(out[:4]+batch+[footer])+"\n")


if __name__=="__main__":
    main()
