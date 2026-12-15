from collections import defaultdict
from pathlib import Path
from math import prod

from finite_form import interior_parts, interior_square, substitute_la

HERE = Path(__file__).resolve().parent
OUT = HERE / ".olean_bench"
BITS = 44
WIDTHS = (15, 11, 19, 10, 17, 19)
CHUNK_SLOTS = 64


def coords(key):
    m, r, u, v, x, y, z, e = key
    assert x == 0
    return -r, (e, z, y, v, u, -m)


def offset(key):
    r, values = coords(key)
    index = 0
    for i, width in reversed(list(zip(values, WIDTHS))):
        assert 0 <= i < width
        index = index * width + i
    return r, index


def rows(poly, denominator):
    result = defaultdict(dict)
    for key, value in poly.items():
        r, i = offset(key)
        scaled = value * denominator
        assert scaled.denominator == 1 and i not in result[r]
        result[r][i] = int(scaled)
    return result


def integer(value):
    return (f"(-0x{-value:x})" if value < 0 else f"0x{value:x}")


def expression(points, full_start=0):
    lo = min(points, default=full_start)
    hi = max(points, default=lo)
    if hi - lo < CHUNK_SLOTS:
        packed = sum(value << (BITS * (index-lo)) for index,value in points.items())
        return f"shift {integer(packed)} {BITS*(lo-full_start)}"
    split = (hi+lo+1)//2
    low = {i:c for i,c in points.items() if i < split}
    high = {i:c for i,c in points.items() if i >= split}
    return f"(\n  {expression(low,full_start)} + {expression(high,full_start)})"


def data_defs(name, data, *, word_slots):
    # Store two sign polynomials. Each leaf keeps the digit data of its input
    # table, with no carries or borrows across the leaf's fixed-width slots.
    lines = []
    names = []
    for r, points in data.items():
        def gen_tree(points, start=0):
            low_pos = min(points, default=start)
            high_pos = max(points, default=low_pos)
            if high_pos - low_pos < word_slots:
                pos = sum(max(0,c) << (BITS*(i-low_pos)) for i,c in points.items())
                neg = sum(max(0,-c) << (BITS*(i-low_pos)) for i,c in points.items())
                leaf = f"({integer(pos)} - {integer(neg)} : Int)"
                return f"shift {leaf} {BITS*(low_pos-start)}"
            split = (high_pos+low_pos+1)//2
            left = {i:c for i,c in points.items() if i < split}
            right = {i:c for i,c in points.items() if i >= split}
            a, b = gen_tree(left,low_pos),gen_tree(right,split)
            return f"shift ({a} + shift ({b}) {BITS*(split-low_pos)}) {BITS*(low_pos-start)}"
        # Keep balanced construction as separate chunks to limit parser and
        # elaborator working sets. Adjacent blocks have disjoint positions.
        blocks = defaultdict(dict)
        for i,c in points.items():
            blocks[i//65536][i%65536] = c
        for i,v in sorted(blocks.items()):
            lines.append(f"def {name}{r}Block{i} : Int := {gen_tree(v)}")
        offsets = sorted(blocks)
        terms = [f"shift {name}{r}Block{i} {i*65536*BITS}" for i in offsets]
        while len(terms) > 1:
            terms = [f"({terms[i]} + {terms[i+1]})" if i+1<len(terms) else terms[i]
                     for i in range(0,len(terms),2)]
        lines.append(f"def {name}{r} : Int := {terms[0]}")
        names.append(r)
    array = ", ".join(f"{name}{i}" if i in names else "0" for i in range(max(names)+1))
    lines.append(f"def {name} : Array Int := #[{array}]")
    return "\n".join(lines)


def main():
    _,ua,ub,z,p = interior_parts()
    p, z, ua, ub = map(substitute_la,(p,z,ua,ub))
    bound = (sum(abs(c)*18 for c in z.values())**2
             * sum(abs(c)*2 for c in ua.values()) * sum(abs(c)*2 for c in ub.values())**3
             + sum(abs(c)*72 for c in p.values())**2)
    assert bound < 2**(BITS-1)
    positive = [z,z,ua,ub,ub,ub]
    negative = [p,p]
    for i,width in enumerate(WIDTHS):
        pos = sum(max(coords(k)[1][i] for k in factor) for factor in positive)
        neg = sum(max(coords(k)[1][i] for k in factor) for factor in negative) + (4 if i == 1 else 0)
        assert max(pos,neg)<width, (i,width,pos,neg)
    print("carry bound",bound,"inner volume",prod(WIDTHS),flush=True)
    out=["import PackedIdentity","namespace Phase4A","set_option maxRecDepth 10000",
         "set_option maxHeartbeats 0"]
    for name,poly,scale in [('z',z,18),('a',ua,2),('b',ub,2),('p',p,72)]:
        out.append(data_defs(name, rows(poly,scale),word_slots=48))
    out.append(f"def q4 : Int := shift 1 {BITS * 4 * WIDTHS[0]}")
    check=["import IdentityFactors","namespace Phase4A","set_option maxRecDepth 100000",
           "set_option maxHeartbeats 0"]
    (OUT/"IdentityFactors.lean").write_text("\n".join(out)+"\nend Phase4A\n")
    for i,data in sorted(rows(interior_square(),5184).items()):
        path=OUT/f"IdentityR{i}.lean"
        path.write_text("\n".join(check+[data_defs("table", {i:data},word_slots=48),
                   f"theorem identityR{i} : source {i} z a b p q4 = table{i} := by decide +kernel",
                   "end Phase4A"])+"\n")
        print(i,len(data),path.stat().st_size)
    

if __name__=="__main__":
    main()
