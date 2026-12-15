"""Exact conic coverage of the 120 Schur projections by two-term certificates."""
from affine import charts
from fractions import Fraction as Q
from itertools import product

BAD=('113','122','131')
POS=('311','221','212')
def label(p):return ''.join(map(str,p))
def power(s):return tuple(map(int,s))
def vector(row):return {label(p):Q(c) for p,c in row}


def decompose(row,certificates):
    v=vector(row)
    targets=[p for p in BAD if p in v]
    options=[[e for e in certificates if e[0]==p and e[1] in v and v[p]*e[2]<=v[e[1]]] for p in targets]
    for assignment in product(*options):
        spent={}
        for p,g,r in assignment:
            spent[g]=spent.get(g,Q(0))+v[p]*r
        if all(c<=v[g] for g,c in spent.items()):
            return assignment
    return None


def select():
    # These bounds only select candidates. No sampled values enter the proof.
    costs={
      '113':{'221':'1/8','212':'1/8','230':'1/8','203':'1/8','023':'1/4','032':'1/4','014':'1/2','041':'3/4'},
      '122':{'023':'1/3','212':'1/2','203':'2/3','032':'3/4','014':1},
      '131':{'212':'1/8','023':'1/4','032':'1/4','203':'1/4','221':'1/4','014':'1/2','041':3}}
    candidates=[(p,g,Q(r)) for p,z in costs.items() for g,r in z.items()]
    rows=set(charts().values())
    cover=lambda cs:sum(decompose(row,cs) is not None for row in rows)
    best=cover(candidates)
    # Remove less useful pairs first. Prefer neighboring powers in the same gain.
    def cost(c):
        p,g,r=c
        return sum(abs(int(a)-int(b)) for a,b in zip(p,g))+int(p[0]!=g[0])+int(p[1]!=g[1])
    for c in sorted(candidates,key=cost,reverse=True):
        nxt=[a for a in candidates if a!=c]
        if cover(nxt)==best:candidates=nxt
    return candidates,best


if __name__=='__main__':
    print(select())
