"""Dimension-independent commutator bounds and exact centered (5,5) cyclic coefficients."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations,product
from math import comb,gcd
import json


@lru_cache(None)
def canonical(w):
    return min(v[k:]+v[:k] for v in (w,w[::-1]) for k in range(len(w))) if w else ''


def append(poly,letter,k):
    out=defaultdict(F)
    for w,c in poly.items():
        for h in range(min(2-w.count(letter),k)+1):
            out[w+letter*h]+=c*comb(k,h)
    return out


def leading(n,m):
    g=gcd(n,m)
    s=m//g
    table={(0,0):{'':1}}
    for i,j in product(range(n+1),range(m+1)):
        if i+j:
            out=defaultdict(F)
            if i:
                out.update(append(table[i-1,j],'X',s))
            if j:
                for key,v in append(table[i,j-1],'Y',1).items():
                    out[key]+=v
            table[i,j]=out
    rhs={'':1}
    for j in range(m):
        rhs=append(append(rhs,'X',n//g),'Y',1)
    coefficients=defaultdict(F)
    for w in set(table[n,m]) | set(rhs):
        value=table[n,m].get(w,0)/comb(n+m,n)-rhs.get(w,0)
        coefficients[canonical(w)]+=value
    c=F(n*(n+m)*s*s*(m-1),24)
    assert {w:v for w,v in coefficients.items() if v}=={'XXYY':2*c,'XYXY':-2*c}
    return c


def residual_poly(m):
    # Coefficients of all linear subsequences of the fixed balanced word.
    balanced={'':1}
    for char in 'XY'*m:
        out=defaultdict(int,balanced)
        for w,v in balanced.items():
            out[w+char]+=v
        balanced=out
    blocks={}
    for i,j in product(range(2,m+1),repeat=2):
        words=defaultdict(F)
        for pos in combinations(range(i+j),i):
            w=''.join('X' if k in pos else 'Y' for k in range(i+j))
            words[canonical(w)]+=F(comb(m,i)*comb(m,j),comb(i+j,i))-balanced.get(w,0)
        assert sum(words.values())==0
        blocks[i,j]=words
    return blocks


def trace_distance(words,start):
    # For an adjacent swap, rotate the swapped pair to the front. The complementary
    # word and its reversal differ by exactly the L1 distance of their X positions.
    adj=defaultdict(dict)
    for w in words:
        for k in range(len(w)):
            rot=w[k:]+w[:k]
            if rot[0]==rot[1]:
                continue
            other=canonical(rot[1]+rot[0]+rot[2:])
            tail=rot[2:]
            pos=[j for j,v in enumerate(tail) if v=='X']
            rev=[len(tail)-1-j for j in pos[::-1]]
            cost=F(sum(abs(j-l) for j,l in zip(pos,rev)),2)
            adj[w][other]=min(adj[w].get(other,cost),cost)
            adj[other][w]=min(adj[other].get(w,cost),cost)
    dist={start:F(0)}
    queue=[(F(0),start)]
    while queue:
        cost,w=heappop(queue)
        if cost==dist[w]:
            for other,inc in adj[w].items():
                value=cost+inc
                if other not in dist or value<dist[other]:
                    dist[other]=value
                    heappush(queue,(value,other))
    assert set(dist)==set(words)
    return dist


def improved(m):
    costs={}
    block_data=[]
    for (i,j),words in residual_poly(m).items():
        if (i,j)==(2,2):
            continue
        options=[]
        for ref in words:
            dist=trace_distance(words,ref)
            options.append((sum(abs(v)*dist[w] for w,v in words.items()),ref))
        cost,ref=min(options)
        costs[i,j]=cost
        block_data.append(dict(i=i,j=j,coefficients={w:str(v) for w,v in words.items() if v},
                               reference=ref,commutator_bound=str(cost)))
    c=leading(m,m)
    def tail(t):
        return sum(cost*t**(i+j-4) for (i,j),cost in costs.items())
    k=max(k for k in range(101) if tail(F(k,100))<c)
    rho=F(k,100)
    from asymptotic import mean_fractional
    from structure import mat, power
    import numpy as np
    # Both exact symmetric matrices have maximum absolute row sum at most rho.
    x=rho/4*mat([[1,2,0],[2,-1,1],[0,1,2]])
    y=rho/4*mat([[2,0,-1],[0,1,2],[-1,2,-1]])
    a=np.eye(3,dtype=object)+x
    b=np.eye(3,dtype=object)+y
    d=mean_fractional(a,b,m,m)-np.trace(power(a@b,m))
    bracket=x@y-y@x
    norm2=np.trace(bracket.T@bracket)
    assert d>=(c-tail(rho))*norm2>0
    return dict(m=m,leading=str(c),radius=str(rho),tail=str(tail(rho)),
                matrix_check=dict(defect=str(d),commutator_HS_squared=str(norm2),
                                  certified_lower_bound=str((c-tail(rho))*norm2)),
                remaining_lower_coefficient=str(c-tail(rho)),
                spectral_condition_number_cap=str((1+rho)/(1-rho)),blocks=block_data)


if __name__=="__main__":
    rows=[]
    for m,degrees in [(4,range(1,25)),(5,[3,4,5,6,7,8,10]),
                      (6,[3,4,5,6,7,8,9,12]),(7,[4,5,7]),(8,[4,5,6,7,8,9,12])]:
        for n in degrees:
            s=m//gcd(n,m)
            N=n*s
            c=leading(n,m)
            rho=F(1,1)
            while N*(N-1)*m*(m-1)*((1+rho)**(N+m-4)-1)>=c:
                rho/=2
            rows.append(dict(n=n,m=m,s=s,leading=str(c),dyadic_equal_radii=str(rho)))
    print(json.dumps(dict(general_samples=rows,sharper_diagonal=[improved(m) for m in (4,5,6)]),
                     indent=2))
