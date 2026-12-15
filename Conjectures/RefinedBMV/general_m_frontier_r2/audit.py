"""Verify serialized certificates by enumerating every ordered word; no conic solver used."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import sys

from intervals import exponential,quartic_weight
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'general_m_frontier'))
from replay import positive, check

def audit(row):
    grid=list(map(Q,row['grid']))
    d=len(grid)
    g=iter(map(Q,row['grams']))
    address={}
    blocks=[]
    for a,c in product(range(d),repeat=2):
        keep=[k for k in range(d) if not a==c==k]
        ax=list(map(Q,row['axes'][len(blocks)]))
        assert len(ax)==len(keep) and min(ax)>0
        block=[[None]*len(keep) for _ in keep]
        for i,x in enumerate(keep):
            for j,y in enumerate(keep[:i+1]):
                val=next(g)
                idx=len(blocks),i,j
                item=idx,val,ax[i]*ax[j]
                address[a,c,x,y]=address[a,c,y,x]=item
                block[i][j]=block[j][i]=item
        blocks.append(block)
    assert next(g,None) is None
    extra=2*(exponential(Q(row['radius'])).bounds()[1]-1)
    uncertainty={}
    for w in product(range(d),repeat=4):
        if len(set(w))==1:
            continue
        nodes=tuple(sorted(grid[i] for i in w))
        a=4*(quartic_weight(nodes,row['hi']).bounds()[0]-extra)
        b=4*(quartic_weight(nodes,row['lo']).bounds()[1]+extra)
        items=[]
        for s in range(4):
            i,j,k,l=w[s:]+w[:s]
            if (i,k,j,l) in address:
                items.append(address[i,k,j,l])
        assert a<=b and sum(v for _,v,_ in items)==(a+b)/2
        e=(b-a)/(2*sum(sc for _,_,sc in items))
        for pos,_,_ in items:
            assert uncertainty.setdefault(pos,e)==e
    for block in blocks:
        penalized=[]
        for i,line in enumerate(block):
            radius=sum(uncertainty[p] for p,_,_ in line)
            penalized.append([v/sc-(radius if i==j else 0) for j,(_,v,sc) in enumerate(line)])
        assert positive(penalized)
    return dict(grid=row['grid'],lo=row['lo'],hi=row['hi'],radius=row['radius'],
                words=d**4,blocks=len(blocks),exact_center_residual='0',interval_diagonal_dominance=True)


if __name__=='__main__':
    cert=list(map(json.loads,open('wide.log')))[1]['certificate']
    wide=check(cert,False)
    print(json.dumps(dict(kind='round_1_wide',**wide)))
    for path in sys.argv[1:] or ['uniform.log']:
        groups=defaultdict(list)
        for row in map(json.loads,open(path)):
            out=audit(row)
            groups[tuple(row['grid'])].append((row['lo'],row['hi']))
            print(json.dumps(out),flush=True)
        for key,spans in groups.items():
            assert spans[0][0]==1 and spans[-1][1] is None
            assert all(hi+1==lo for (_,hi),(lo,_) in zip(spans,spans[1:]))
            print(json.dumps(dict(check='all_positive_integers_and_infinity',grid=key,brackets=len(spans))))

