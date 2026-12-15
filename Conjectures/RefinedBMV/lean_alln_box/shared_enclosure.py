"""Evaluate selected canonical pairs using a previously materialized F1 rectangle."""
from collections import defaultdict
from pathlib import Path
import json,pickle,sys,time
SRC=Path(__file__).resolve().parent
from merged_enclosure import project,as_int,power_bounds,bernstein_bounds
from flint import fmpz

def evaluate(tile,pairs,cache=None):
    src=SRC/'.olean_box'/(tile+'_planes')
    layout=json.loads((src/'layout.json').read_text())
    K,L,d=map(layout.get,('betaCap','qCap','degree'))
    output={key:[] for key in pairs}
    for kind in ('Signed','MajorJet','LowerNorm','UpperNorm','Mass'):
        start=time.monotonic()
        eps=kind in ('Signed','MajorJet')
        s=3*d+1 if eps else 1
        orig=2*d+1 if eps else 1
        width=layout['widths'][kind]
        out={k:0 for k in pairs}
        for factor,right,sign in [('G','H',1),('P','Q',-1 if kind=='Signed' else 1)]:
            with (src/(kind+right+'.bin')).open('rb') as f:rows=pickle.load(f)
            packed=[as_int({i//orig*s+i%orig:v for i,v in row.items() if v},width) for row in rows[:max(pairs)+1]]
            with (src/(kind+factor+'Squares.bin')).open('rb') as f:
                square=[fmpz(pickle.load(f)) for _ in range(max(pairs)+1)]
            for k,ls in pairs.items():
                modulus=fmpz(1)<<(width*s*(max(ls)+1))
                out[k]+=sign*sum((square[k-j]%modulus)*(packed[j]%modulus) for j in range(k+1) if packed[j])%modulus
            del square,packed,rows
        for k,ls in pairs.items():
            indices=sorted(l*s+j for l in ls for j in range(d+1 if eps else 1))
            vals=project(out[k],width,indices)
            output[k].append({l:tuple(vals.get(l*s+j,0) for j in range(d+1 if eps else 1)) for l in ls})
        if cache:
            with (cache/(kind+'.pickle')).open('wb') as stream:
                pickle.dump({k:output[k][-1] for k in pairs},stream,protocol=5)
        print(tile,kind,'wall',round(time.monotonic()-start,2),flush=True)
    good=[];bad=[]
    for k,ls in pairs.items():
        signed,kept,lower,upper,mass=output[k]
        for l in ls:
            coeffs=signed[l];err=upper[l][0]-lower[l][0]+mass[l][0]-sum(kept[l])
            if not (upper[l][0]>=lower[l][0] and mass[l][0]>=sum(kept[l])):raise ValueError(('invalid error',k,l))
            lo=power_bounds(coeffs)[0]
            if lo<=err:lo=bernstein_bounds(coeffs)[0]
            if lo>err:good.append((k,l,coeffs,err))
            else:bad.append((k,l))
    print('passed',len(good),'failed',len(bad),'uncovered',bad[:30],flush=True)
    if cache:
        with (cache/'margins.pickle').open('wb') as stream:pickle.dump((good,bad),stream,protocol=5)
    return good,bad

if __name__=='__main__':
    tile=sys.argv[1]
    cache=None
    if sys.argv[2]=='--interval':
        ks=set(range(int(sys.argv[3]),int(sys.argv[4])+1))
        cache=SRC/'.olean_box'/('candidate-'+tile+'-'+sys.argv[3]+'-'+sys.argv[4]);cache.mkdir(exist_ok=True)
    else:ks=set(map(int,sys.argv[2:]))
    by=defaultdict(set)
    for nm in (SRC/'.olean_box').glob('BoxMargins*_points.json'):
        for k,l,*_ in json.loads(nm.read_text())['entries']:
            if k in ks:by[k].add(l)
    evaluate(tile,{k:sorted(ls) for k,ls in sorted(by.items())},cache)
