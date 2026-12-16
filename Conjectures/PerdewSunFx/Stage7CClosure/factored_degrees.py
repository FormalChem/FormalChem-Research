"""Degree search on archived G96 grids. This does not certify the analytic samples.

Keep the Chebyshev rectangle [0,dt] x [0,du]. Charge the l1 norm of the
discarded coefficients to every Bernstein control of the retained rectangle.
Order by control count, then by dt. The degree-16 Cauchy error budget is
reserved in full. The transform always uses the original 289 samples.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import json
from math import comb
from multiprocessing import get_context
from pathlib import Path
from time import monotonic

from flint import arb, arb_mat, ctx, fmpq
from signed_inventory import export

ctx.prec = 224
indices = range(17)
pairs = sorted(((i,j) for i in indices for j in indices),
               key=lambda ij: ((ij[0]+1)*(ij[1]+1), *ij))
weights = [1 if i in (0,16) else 2 for i in indices]
dct = arb_mat([[arb.cos_pi_fmpq(fmpq(i*j,16))*weights[i]*weights[j]/32
                for j in indices] for i in indices])


def basis(n):
    return arb_mat([[arb(fmpq(sum((-1)**(i-h)*comb(2*i,2*h)*comb(n-i,k-h)
                                 for h in range(min(i,k)+1)), comb(n,k)))
                     for i in range(n+1)] for k in range(n+1)])


bern = [basis(n) for n in indices]


def search(grid, top):
    co = (dct*arb_mat(17,17,grid)*dct.transpose()).entries()
    # At an endpoint, dropping a term of the wrong sign costs twice its
    # magnitude. This gives a necessary condition for each candidate.
    k = max((0,16,272,288), key=grid.__getitem__)
    slack = top-grid[k]
    a,b = divmod(k,17)
    mt = mu = 0
    for h,x in enumerate(co):
        i,j = divmod(h,17)
        if (-1)**((a*i+b*j)//16)*x*2 < -slack:
            mt,mu = max(i,mt),max(j,mu)
    for t,u in pairs:
        if t < mt or u < mu:
            continue
        c = arb_mat([co[17*i:17*i+u+1] for i in range(t+1)])
        error = sum(abs(x) for h,x in enumerate(co) if h//17>t or h%17>u)
        controls = (bern[t]*c*bern[u].transpose()).entries()
        gap = top-max(x.upper() for x in controls)-error
        if gap >= 0:
            return t,u,float(gap.lower())
        if not any(x+error > top for x in controls):
            raise ArithmeticError("ambiguous degree comparison")
    return None, None, None


def analyze(batch):
    folder,rows = batch
    a,b = (Fraction(x,2**31) for x in rows[0][2:4])
    name = f"{a.numerator}_{a.denominator}.json"
    src = json.loads((folder/name).read_text())
    result = []
    for i,j,l,r,c,d,q,e in rows:
        box = src["band"]["boxes"][j]
        if ((a,b) != (Fraction(l,2**31),Fraction(r,2**31)) or
            [Fraction(box[key]) for key in ("ta","tb","uc","ud","rem")] !=
            [a,b,Fraction(c,2**17),Fraction(d,2**17),Fraction(e,2**100)] or
            Fraction(box["poly"][0]["c"]) != Fraction(-q,2**100)):
            raise ValueError((i,j))
        g = src["witnesses"][j]["G96"]
        top = -q//16
        if top*16 != -q:
            raise ValueError((i,j,top))
        # Re-round to 80 bits. The original error plus half an 80-bit
        # unit is < 2^-80. Reserve 34 such units for the node error.
        g80 = [((x + 2**15) >> 16) << 16 for x in g]
        cap80 = top - 34*(2**16 - 1)
        low = (None, None, None) if max(g80) > cap80 else search(g80, cap80)
        result.append((i,j,*search(g,top),top-max(g),*low))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("--output", type=Path, default=Path("build/stage7c5"))
    parser.add_argument("-j", type=int, default=12)
    args = parser.parse_args()
    start = monotonic()
    export(args.output)
    groups = defaultdict(list)
    for line in (args.output/"remaining_7c4.tsv").read_text().splitlines()[1:]:
        row = tuple(map(int,line.split()))
        groups[row[0]].append(row)
    counts, coarse = Counter(), Counter()
    with get_context("fork").Pool(args.j) as pool, (args.output/"degrees.tsv").open("w") as f:
        print("band","box","dt","du","slack_lb_2^-96","node_gap_2^-96",
              "dt80","du80","slack80_lb_2^-96",sep="\t",file=f)
        for batch in pool.imap(analyze, [(args.witnesses,v) for v in groups.values()]):
            for i,j,t,u,s,g,x,y,z in batch:
                if t is None:
                    raise ArithmeticError((i,j,"full 96-bit Bernstein bound failed"))
                coarse[x,y] += 1
                print(i,j,t,u,s,g,x,y,z,sep="\t",file=f)
                counts[t,u] += 1
    print("degree_counts_80", coarse.most_common())
    print("degree_counts_96", sorted(counts.items()))
    print("bands",len(groups),"total",sum(counts.values()),"low",
          sum(n for (i,j),n in counts.items() if i<=4 and j<=8),
          "wall_s",round(monotonic()-start,2))
