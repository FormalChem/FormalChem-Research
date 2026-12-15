"""Search for reduced raw STO lists, omitting selected powers."""
from trial import CI
from search import shared
from exact import counts
def prune(z,dims,max_removed=5):
    b=shared(z,dims)
    for _ in range(max_removed):
        e,cd,n=CI(b).optimize()
        print(b,e,counts(b)['unique_radial_coulomb_integrals'])
        if e> -7.49702: break
        scores=[]
        for l,g in enumerate(b):
            for i in range(len(g)):
                h=b[:l]+[g[:i]+g[i+1:]]+b[l+1:]
                score=CI(h).optimize()[0]
                if score< -7.49702:
                    scores.append((counts(h)['unique_radial_coulomb_integrals'],score,h))
        if not scores:break
        b=min(scores)[-1]
if __name__=='__main__':
    for z in [[.5,4],[.5,4.5],[.48,4.2]]:
        prune(z,[[4,5],[3,5],[2,4]])
