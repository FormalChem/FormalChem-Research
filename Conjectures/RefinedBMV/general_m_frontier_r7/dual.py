"""Strict polynomial-cone separation with rational integer moment tables."""
from itertools import combinations_with_replacement
import json,sys
from math import gcd
import numpy as np
import clarabel
from scipy import sparse
from sextic import equations,HERE,orbit
from itertools import product
from collections import Counter

def layout(n,extra,pooled=False):
    specs,keys,rows=equations(n,extra)
    if pooled:
        whole=[list(r[:-1]) for r in rows]
        target=[r[-1] for r in rows]
        pos={w:i for i,w in enumerate(keys)}
        for j in range(extra):
            s,labels,small=equations(n,j)
            specs+=s
            segment=[[0]*(len(small[0])-1) for w in keys]
            for w,r in zip(labels,small):
                images=Counter(orbit(tuple(a+t.count(i) for i,a in enumerate(w))) for t in product(range(6),repeat=extra-j))
                for v,c in images.items():
                    t=pos[v];segment[t]=[x+c*y for x,y in zip(segment[t],r)]
            for row,tail in zip(whole,segment):row.extend(tail)
        rows=[r+[v] for r,v in zip(whole,target)]
    return specs,keys,rows

def search(n,extra,pooled=False):
    specs,keys,rows=layout(n,extra,pooled)
    m=np.asarray(rows,dtype=float)
    goal=m[:,-1]
    chunks=[goal[None,:]/max(abs(goal))]
    rhs=[-1.e-4 if pooled else -1.]
    cones=[clarabel.NonnegativeConeT(1)]
    offset=0
    for _,_,fs in specs:
        size=len(fs)
        index={key:j for j,key in enumerate(combinations_with_replacement(range(size),2),offset)}
        ix=[index[i,j] for j in range(size) for i in range(j+1)]
        sf=np.array([1 if i==j else 2**-.5 for j in range(size) for i in range(j+1)])
        chunks.append(-m[:,ix].T*sf[:,None])
        rhs.extend(-(1.e-5 if pooled else 1.)*int(i==j) for j in range(size) for i in range(j+1))
        cones.append(clarabel.PSDTriangleConeT(size))
        offset+=len(ix)
    settings=clarabel.DefaultSettings()
    settings.max_threads=1;settings.verbose=False
    settings.chordal_decomposition_enable=False
    if pooled:
        settings.tol_feas=settings.tol_gap_abs=settings.tol_gap_rel=1e-10
        settings.max_iter=300
    sol=clarabel.DefaultSolver(sparse.eye(len(keys),format='csc'),np.zeros(len(keys)),
             sparse.csc_matrix(np.vstack(chunks)),np.array(rhs,dtype=float),cones,settings).solve()
    print(n,extra,sol.status,flush=True)
    if str(sol.status) not in ('AlmostSolved','Solved'):return
    for scale in ((10**k for k in range(4,13)) if pooled else (1,4,16,64,256,1024)):
        y=[round(scale*x) for x in sol.x]
        div=gcd(*y)
        y=[x//div for x in y]
        vals=[sum(a*b for a,b in zip(y,c)) for c in zip(*rows)]
        if vals[-1]>=0:continue
        pos=0;minima=[]
        for _,_,fs in specs:
            size=len(fs);aa=np.zeros((size,size))
            for i,j in combinations_with_replacement(range(size),2):
                aa[i,j]=aa[j,i]=vals[pos]/(1+(i!=j));pos+=1
            minima.append(float(min(np.linalg.eigvalsh(aa))))
        if min(minima)>1e-6:
            print('integer dual',scale,'range',min(y),max(y),'target',vals[-1],'min eig',minima,flush=True)
            (HERE/(('pooled_' if pooled else '')+f'dual_{n}_{extra}.json')).write_text(json.dumps(dict(n=n,total_sum_power=extra,pooled=pooled,moments=[[*k,v] for k,v in zip(keys,y) if v],target_pairing=vals[-1],constant_evaluation_offset=10**24 if pooled else 10**9,anchor_weights=[s[:2] for s in specs]))+'\n')
            return

if __name__=='__main__':
    pooled='--pooled' in sys.argv
    for extra in (int(a) for a in sys.argv[1:] if a!='--pooled'):search(6,extra,pooled)
