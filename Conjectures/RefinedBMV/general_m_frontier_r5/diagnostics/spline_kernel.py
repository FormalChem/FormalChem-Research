"""Fixed-degree truncated-power test for the positive Mellin moment representation."""
from fractions import Fraction as Q
from functools import cache
from math import comb, prod
from itertools import combinations_with_replacement
from affine import EDGES, border


def weights(roots,t,d):
    roots = tuple(map(Q,roots))
    nodes = [r**4 for r in roots]
    t = Q(t)
    @cache
    def W(slot):
        values = [max(Q(0),nodes[i]-t)**(d+3) for i in slot]
        for k in (1,2,3):
            values = [comb(d+3,k)*max(Q(0),nodes[slot[i]]-t)**(d+3-k)
                      if slot[i] == slot[i+k] or nodes[slot[i]] == nodes[slot[i+k]] else
                      (values[i+1]-values[i])/(nodes[slot[i+k]]-nodes[slot[i]])
                      for i in range(4-k)]
        return values[0]/comb(d+3,3) - max(Q(0),prod(roots[i] for i in slot)-t)**d
    return W


def raw(W):
    z = {}
    for (p,slots),c in border().items():
        z[p] = z.get(p,0)+c*prod(W(s) for s in slots)
    return z


def scan():
    for d in [1,2,3,4,6,8,12]:
        witness=None
        failure_count=0
        for roots in [(1,2,3),(1,3,4),(1,2,6),(3,4,5),(5,6,9),(1,8,9)]:
            thresholds = sorted({prod(roots[i] for i in s) for s in combinations_with_replacement(range(3),4)}|{0})
            for lo,hi in zip(thresholds,thresholds[1:]):
                for t in [(lo+hi)/Q(2),Q(lo)]:
                    W=weights(roots,t,d)
                    for i,j in EDGES:
                        def w(count):
                            return W((i,)*(4-count)+(j,)*count)
                        if 4*w(1)*w(3)<w(2)**2:
                            witness=dict(kind='binary',d=d,roots=roots,t=str(t),edge=(i,j))
                    z=raw(W)
                    if all(c>=0 for c in z.values()):continue
                    for i in range(-6,7):
                        for j in range(-6,7):
                            # Floating search, followed by exact rational verification.
                            x,y=10.**i,10.**j
                            if sum(float(c)*x**p[0]*y**p[1] for p,c in z.items())>=0:continue
                            p01,p02=Q(10)**i,Q(10)**j
                            v=sum(c*p01**p[0]*p02**p[1] for p,c in z.items())
                            if v<0:
                                witness=dict(kind='border',d=d,roots=roots,t=str(t),p=(str(p01),str(p02),'1'),det=str(v))
                                failure_count+=1
                                break
                        if witness:break
                    if witness:break
                if witness:break
            if witness:break
        print(d,witness,flush=True)


if __name__=='__main__':scan()
