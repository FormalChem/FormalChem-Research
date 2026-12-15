"""Find rational opposite-vertex Gram matrices by facial reduction."""
import argparse
from fractions import Fraction as Q
from itertools import permutations
import json
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'assault_quartic'))
import quartic_search as qs
from faces import exposer, restrict, recover_on_common_denominator, identify_exposer
from gram_solver import solve
from verify_quartic import denominator, with_explicit_ldl


def bridge(n):
    q, r = divmod(n, 4)
    # fourth roots. Each shifted feature produces (xyzw)^(4q).
    simple = [[(1,1,0,1),(0,1,1,-1)], [(0,2,0,1),(1,0,1,-1)],
              [(2,0,0,1),(0,0,2,-1)]]
    if r == 2:
        # square-root variables in the elementary opposite-pair identity
        simple = [[(2,0,2,1),(0,4,0,-1)], [(2,2,0,1),(0,2,2,-1)]]
    if r == 3:
        simple = [[(2-i,4-j,2-k,c) for i,j,k,c in f] for f in simple]
    weight = Q(comb(n+3,3),2)
    return [with_explicit_ldl(dict(family='opposite', weight='one', basis='explicit',parity=None,
                denominator_powers=[0]*7,
                indices=[[(i+2*q,j+4*q,k+2*q,c) for i,j,k,c in f]],
                matrix=[[weight]],ldl_pivots=[weight])) for f in simple]


def search(n,total,mode):
    common = (0,0,total,0,0,0,0)
    root = 2 if mode == 'direct' and n%4==2 else 4 if mode=='direct' else 1
    deg=n*root
    cols,specs,rhs,_=qs.build(n,root,(0,total,0),'original',near_balanced=(mode!='direct'),
                     weights=True,basis='monomial',schur=False,node_weight=bool(total) or n%2==0)
    if mode=='bridge' and n%4==2:
        q=n//4
        alt={tuple(q+i for i in v):Q(2*comb(n+3,3),6) for v in set(permutations((1,1,0,0)))}
        for v in ((0,1,0,1),(1,0,1,0)):
            k=tuple(q+i for i in v)
            alt[k]-=comb(n+3,3)
        rhs=qs.add(rhs,qs.multiply(denominator(common),alt))
    keys=[k for k in qs.compositions(deg+total,4) if k[0]<=k[2] and k[1]<=k[3]
          and (k[0],k[2])<=(k[1],k[3]) and (rhs.get(k) or any(c.get(k) for c in cols))]
    rows=[tuple(c.get(k,0) for c in cols)+(rhs.get(k,0),) for k in keys]
    sizes=[len(b.indices[1]) for b in specs]
    transforms=None
    def cut(candidates):
        nonlocal rows,sizes,transforms
        faces=[e for f in candidates if (e:=exposer(rows,sizes,[f.get(k,0) for k in keys]))]
        if faces:
            rows,transforms=restrict(rows,sizes,faces,transforms)
            sizes=[len(b) for b in transforms]
    d=deg
    if total==1:
        cut([{(0,0,0,d+1):5,(0,0,1,d):-4,(0,1,d-1,1):1}])
        cut([{(0,1,0,d):15,(0,1,1,d-1):-12,(1,1,1,d-2):3,(0,1,d-1,1):-2}])
    if total==0:
        cut([{(0,0,0,d):1,(0,0,k,d-k):-2,(0,k,d-2*k,k):1} for k in range(1,(d-1)//3+1)])
        cut([{(0,1,0,d-1):2,(0,1,1,d-2):-2,(0,1,2,d-3):-2,
              (1,1,1,d-3):2,(1,1,2,d-4):-2,(1,2,d-5,2):2}])
        for k in range(1,(d-1)//2+1):
            cut([{(0,k,0,d-k):1,(0,k,1,d-1-k):-2,(1,k,1,d-2-k):1}])
    for iteration in range(12):
        keys,rows=map(list,zip(*[(k,row) for k,row in zip(keys,rows) if any(row)]))
        point,dual,info=solve(sizes,rows,150,tolerance=1e-10)
        print(n,total,mode,sizes,info,flush=True)
        if info['scaled_minimum_eigenvalue']>1e-7 and info['scaled_residual']<1e-6:
            recovered=recover_on_common_denominator(rows,point,sizes)
            if recovered:
                matrices,ps=recovered
                blocks=[]
                for idx,(spec,m,p) in enumerate(zip(specs,matrices,ps)):
                    if m:
                        b={**qs.storable(spec),'matrix':m,'ldl_pivots':p}
                        if transforms is not None:
                            b['transform']=transforms[idx]
                        blocks.append(with_explicit_ldl(b))
                result=dict(n=n,mode=mode,root=root,common=common,blocks=blocks,
                            bridge=bridge(n) if mode=='bridge' else [])
                (HERE/f'quartic_{n}.json').write_text(json.dumps(result, default=str)+'\n')
                print('recovered',n,flush=True)
                return True
        if info['scaled_minimum_eigenvalue'] < -1e-5 or info['scaled_residual']>1e-4:
            return False
        extra=identify_exposer(rows,sizes,dual)
        if not extra:
            return False
        rows,transforms=restrict(rows,sizes,[extra[0]],transforms)
        sizes=[len(b) for b in transforms]


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('degrees',nargs='+',type=int)
    args=parser.parse_args()
    for n in args.degrees:
        if n==1:
            result=dict(n=1,mode='bridge',root=1,common=[0]*7,blocks=[],bridge=bridge(1))
            (HERE/'quartic_1.json').write_text(json.dumps(result,default=str)+'\n')
            continue
        for mode,total in [('bridge',0),('bridge',1),('direct',0),('direct',1)]:
            if mode=='direct' and n*4//__import__('math').gcd(n,4)>22:
                continue
            if search(n,total,mode):
                break
