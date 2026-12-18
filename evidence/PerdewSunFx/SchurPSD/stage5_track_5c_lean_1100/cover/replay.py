"""Replay exact geometry, direct cells and transformed leaf residuals."""
import json
import sys
from collections import Counter,defaultdict
from math import comb
from high_degree import Cover, TRACK, Q, T, U, S, F, up, GOALS, DEGREES, fmpz_mat
from cover import evaluate,ORDERS
from shard import tensors,leaves
from anchors import centers

def replay(goal,d,rank6=False):
    from smaller import smaller
    stem="rank6_" if rank6 else ""
    data=json.loads((TRACK/'cover'/f'{stem}{goal}_d{d}.json').read_text())
    cover=Cover(d,goal,smaller(goal) if rank6 else None)
    e=cover.e
    e.tails()
    assert F(data['cost'])==e.cost<F(goal)
    assert data['domain_scale']==Q and data['degree']==d and data['goal']==goal
    assert data['tail']==[list(x) for x in e.tail]
    assert e.tail[0][0]==0 and e.tail[-1][1]==Q
    assert all(z[1]==y[0] for z,y in zip(e.tail,e.tail[1:]))
    assert all(z[2]>=0 for z in e.tail) and e.direct_sign<0<e.small_slack
    assert e.direct_sign==data['direct_sign_units'] and e.small_slack==data['small_gap_units']
    edges=defaultdict(Counter)
    Tm=fmpz_mat([[comb(d,j)*comb(d-j,i-j)*(-1)**(i-j) if j<=i else 0
                  for j in range(d+1)] for i in range(d+1)])
    polys=direct=bern=0
    minimum=None
    for panel in data['panels']:
        a,b,c,h,code=panel
        assert T<=a<b<=Q and 0<=c<h<=U and (b-a)%512==(h-c)%512==0
        for x,sign in [(a,1),(b,-1)]:
            edges[x][c]+=sign
            edges[x][h]-=sign
        if not code:
            direct+=1
            hi=evaluate(e.data(a,b,0),c,h,ORDERS[:1],[])[0][1]
            lhs=max(0,b-e.alpha*a*(Q+a)*c//Q**3+hi)
            rhs=e.floor(c,h)+a**6*e.floor(a*c//Q,up(b*h,Q))//Q**6
            assert lhs*b*b<=rhs*Q*Q
            gap=rhs-up(lhs*b*b,Q*Q)
        else:
            polys+=1
            p,_=cover.model(a,b,c,h)
            cover.jet=fmpz_mat(p)
            assert set(code)<={'0','1'} and code.count('1')+1==code.count('0')
            code2,gap=cover.bernstein(a,b,c,h,p)
            assert code2==code
            # Recompute in the local [0,1]^2 power basis. This does not use
            # the centered Bernstein or de Casteljau matrices from generation.
            for leaf in leaves(panel,d):
                bmat,pmat=tensors(cover,panel,leaf)
                assert Tm*bmat*Tm.transpose()==pmat
                bern+=1
        minimum=gap if minimum is None else min(minimum,gap)
    assert {x:{k:v for k,v in y.items() if v} for x,y in edges.items() if any(y.values())}=={
        T:{0:1,U:-1},Q:{0:-1,U:1}}
    stats=data['stats']
    assert (polys,direct,bern)==(stats['taylor'],stats['direct'],stats['subleaves'])
    assert minimum==stats['minimum_gap_units'] and minimum>=0
    args=centers(e,data)
    assert len(args)==stats['unique_center_exp']
    print(goal,d,polys,direct,bern,len(args),sum(x<128 for x in args),minimum,'PASS',flush=True)

if __name__=='__main__':
    rank6=len(sys.argv)>2 and sys.argv[2]=="rank6"
    for goal in (GOALS[1:] if rank6 else GOALS):
        replay(goal,int(sys.argv[1]),rank6)
