"""Newton compression of degree-ten Cholesky SOS, split by independent row/column signs."""
from pathlib import Path
import sys
from ordered_gram import *
from collections import defaultdict
from scipy.spatial import ConvexHull
from scipy.linalg import null_space
R6 = str(Path(__file__).resolve().parent.parent / "general_m_frontier_r6")
if R6 not in sys.path:
    sys.path.insert(0, R6)
from quintic import walks
sys.path.insert(0,str(HERE.parent/'kernel_general'))
from polynomial_gram import compositions

@cache
def cells():
    v=[Counter({tuple(int(i==j) for i in range(6)):1}) for j in range(6)]
    a,b,c,d,e,f=v
    def mul(x,y):
        out=Counter()
        for i,j in x.items():
            for k,l in y.items():out[tuple(m+n for m,n in zip(i,k))]+=j*l
        return out
    ds=[mul(a,a),mul(b,b)+mul(c,c),mul(d,d)+mul(e,e)+mul(f,f)]
    ed=[mul(a,b),mul(a,d),mul(b,d)+mul(c,e)]
    out=defaultdict(Counter)
    for (slot,z,p,t),mult in walks().items():
        if max(slot)==5:continue
        w=tuple(i for i,x in enumerate(slot) for _ in range(x))
        poly={(0,)*6:mult}
        for h,k in zip(ds+ed,z+tuple(2*s+t for s in p)):
            for _ in range(k):poly=mul(poly,h)
        for exp,c in poly.items():out[exp][w]+=c
    return out

@cache
def grouping(keys):
    hs=np.array(keys)[:,:-1]
    hull=ConvexHull(hs)
    groups=defaultdict(list)
    for ix in compositions(5,6):
        if max(hull.equations[:,:-1]@(2*np.array(ix[:-1]))+hull.equations[:,-1])>1e-6:continue
        a,b,c,d,e,f=ix
        g=tuple(x%2 for x in (a+b+d,c+e,f,a,b+c,d+e+f))
        groups[g].append(tuple(ix))
    output=[]
    # At a=0, bd+ce=0 gives diagonal B; every feature must vanish there.
    # b=h,c=j,d=j*t,e=-h*t parametrize an open chart of this variety.
    for basis in groups.values():
        seq=[];eq=defaultdict(list)
        for ix in basis:
            a,b,c,d,e,f=ix
            if a:eq[None].append(ix)
            else:eq[b+e,c+d,d+e,f].append(ix)
        for key,indices in eq.items():
            if key is None:
                seq.extend([{i:1} for i in indices])
            else:
                base=indices[0]
                seq.extend([{i:1,base:-(-1)**(i[4]+base[4])} for i in indices[1:]])
        if seq:output.append(seq)
    return output

def sos(target):
    p={exp:v for exp,row in cells().items() if (v:=sum(c*target[w] for w,c in row.items()))}
    if not p:return None
    gs=grouping(tuple(sorted(p)))
    cols=[]
    for g in gs:
        for i,j in combinations_with_replacement(range(len(g)),2):
            cc=Counter()
            for u,a in g[i].items():
                for v,b in g[j].items():cc[tuple(x+y for x,y in zip(u,v))]+=a*b*(1+(i!=j))
            cols.append(cc)
    keys=sorted(set(p)|{k for c in cols for k in c})
    scale=max(p.values())
    rows=[tuple(c.get(k,0) for c in cols)+(float(p.get(k,0)/scale),) for k in keys]
    pt,du,info=solve(list(map(len,gs)),rows,120,tolerance=1e-9)
    return list(map(len,gs)),info

if __name__=='__main__':
    for k in (2,6,13,20,25,30):
        t=F(1,4)
        w={a:sum(v*t**j for j,v in enumerate(p)) for a,p in polys(5,6,k).items()}
        print(k,sos(w),flush=True)
