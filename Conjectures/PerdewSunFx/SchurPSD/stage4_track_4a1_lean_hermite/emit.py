"""Generate Milestone 1 prototype files. Keep exactly one shard per run."""
from cover import Engine, HOME, Q, T, U, ORDERS
from candidate import candidate
import argparse
import json

SRC=HOME/'.work'/'src'/'PerdewSunSchurPSD'
NS='PerdewSunSchurPSD.HermiteData'

def brackets(a):
    return '['+','.join(a)+']'

def common(e):
    src=(HOME/'common.lean.in').read_text()
    for i,((a,b,c,_),ds) in enumerate(zip(e.gs,e.ds)):
        rows=[]
        for r,s in ORDERS:
            z=ds[r,s][int(s>=2):]
            cs=brackets(brackets(f'⟨{k},{m},{max(v,0)},{max(-v,0)}⟩' for k,m,v in l)
                        for l in reversed(z))
            rows.append(f'⟨{r},{s},{cs}⟩')
        src+=f'\ndef group{i} : Group := ⟨{a},{b},{c},\n{brackets(rows)}⟩\n'
    src+='\ndef groups : List Group := '+brackets(f'group{i}' for i in range(len(e.gs)))+'\n'
    src+='def knots : List Knot := '+brackets(f'⟨{k},{h}⟩' for k,h in zip(e.k,e.h))+'\n'
    src+=f'def alpha : Nat := {e.alpha}\n\nend {NS}\n'
    (SRC/'M1HermiteCertCommon.lean').write_text(src)

def weight(p):
    return 100+p[4].count('0') if p[4] else 12

def partitions(panels):
    # Contiguous cuts so nearby t columns share theta-dependent coefficients.
    target=sum(map(weight,panels))
    x=0
    slabs=[[]]
    for p in panels:
        if len(slabs)<12 and 12*x>=target*len(slabs):
            slabs.append([])
        slabs[-1].append(p)
        x+=weight(p)
    return sorted(slabs,key=lambda slab:sum(map(weight,slab)),reverse=True)

def panel(p):
    a,b,c,d,code=p
    assert 0<a<b and 0<=c<d and (b-a)%512==(d-c)%512==0
    it=iter(code)
    def subtree():
        return '(.split '+subtree()+' '+subtree()+')' if next(it)=='1' else '.leaf'
    tree='some '+subtree() if code else 'none'
    assert next(it,None) is None
    return f'⟨⟨{a},{b}⟩,⟨{c},{d}⟩,{tree}⟩'

def shard(slab,batch):
    src=f"""import PerdewSunSchurPSD.M1HermiteCertCommon
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
namespace {NS}
"""
    for i in range(0,len(slab),batch):
        src+=f'\ndef panels0_{i} : List Panel := '+brackets(map(panel,slab[i:i+batch]))+'\n'
        src+=f'theorem ok0_{i} : panels0_{i}.all (check groups knots alpha) = true := by decide +kernel\n'
        src+=f'#print axioms ok0_{i}\n'
    src+=f'\nend {NS}\n'
    (SRC/'M1HermiteShard0.lean').write_text(src)

def analytic(e, root=SRC):
    root.mkdir(exist_ok=True,parents=True)
    s=(HOME/'taylor.lean.in').read_text().replace('-- WITNESS',candidate(e))
    ns=''
    for line in s.splitlines():
        if line=='namespace Rate':
            ns='Rate.'
        elif line=='end Rate':
            ns=''
        elif line.startswith('theorem '):
            s+='#print axioms PerdewSunSchurPSD.HermiteTaylor.'+ns+line.split()[1]+'\n'
    (root/'M1HermiteTaylor.lean').write_text(s)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--goal',choices=['1.09985','1.105','1.115'],default='1.09985')
    parser.add_argument('--batch',type=int,default=2)
    parser.add_argument('--limit',type=int)
    parser.add_argument('--probe',action='store_true')
    args=parser.parse_args()
    e=Engine(args.goal)
    SRC.mkdir(parents=True,exist_ok=True)
    common(e)
    analytic(e)
    if args.probe:
        e.cover(Q-Q//256,Q,Q//2,Q//2+Q//256)
        e.cover(Q-Q//256,Q,32*Q,64*Q)
        print(e.stats)
        shard(e.panels,args.batch)
        return
    path=HOME/'.work'/args.goal
    panels=json.loads((path/'cover.json').read_text())
    slabs=partitions(panels)
    counts=[{'panels':len(s),'subleaves':sum(p[4].count('0') for p in s),
             'direct':sum(not p[4] for p in s),'weight':sum(map(weight,s))} for s in slabs]
    print(counts[0])
    (path/'shards.json').write_text(json.dumps(counts,allow_nan=False)+'\n')
    shard(slabs[0][:args.limit],args.batch)

if __name__=='__main__':
    main()
