from kernel import *
from summary import combine
from forest import BASE,BENCH
import bench_fast_li5 as old
import bench_compact_li5 as prior
os.environ['OPENBLAS_NUM_THREADS']=os.environ['OMP_NUM_THREADS']=os.environ['MKL_NUM_THREADS']='2'
def main():
    roots,n,l,m,a,z=data()
    rows={v['path']:v for v in map(json.loads,open(HERE/'lp.jsonl'))}
    keep=lambda p:('old' if p in l else 'merged') if a[p]=='p12' else a[p]
    final=combine(roots,a,rows,{p for p,r in rows.items() if r.get('needs_sos')==[]},keep)
    inner=set()
    def walk(p):
        if p in final:return
        inner.add(p);walk(p+'0');walk(p+'1')
    for p in roots:walk(p)
    splits=json.loads((BASE/BENCH['source']).read_bytes())['splits']
    core=FAST.read_text()+"""
namespace Probe
open W4Ionization.LithiumDianion.Fast
def same (b t : Box) := (List.finRange 5).all fun i => (b.lo i).eqv (t.lo i) && (b.hi i).eqv (t.hi i)
def stitch (b : Box) (i : I) (c : Q) (l u : Box) :=
  (b.lo i).lt c && c.lt (b.hi i) && same (b.child i c false) l && same (b.child i c true) u
end Probe
"""
    for kind in sys.argv[1:]:
        stats=Counter()
        body=['open W4Ionization.LithiumDianion.Fast',*old.header('Core')[3:]]
        if kind=='old':body.append(prior.PACKED)
        pop=sorted(inner) if kind=='assembly' else [p for p in final if final[p]==kind]
        paths=random.Random(20261213).sample(pop,50 if kind=='assembly' else 10)
        for idx,p in enumerate(paths):
            if kind=='assembly':
                i=splits[p][0];cut=n[p+'0'][i][1]
                term=f'stitch {old.boxlit(n[p])} {i} {old.qlit(cut)} {old.boxlit(n[p+"0"])} {old.boxlit(n[p+"1"])}'
            elif kind=='old':
                body.extend(prior.emit_compact(n[p],l[p][1],idx,stats,'packed'))
                term=f'checkLeaf compact{idx}Box compact{idx}Leaf'
            else:
                payload=l[p][1] if p in l else l[m[p][2]][1]
                body.append(old.emit_leaf(p,n[p],kind,payload,'leaf'+str(idx)))
                term=f'checkLeaf {old.boxlit(n[p])} leaf{idx}'
            body.append(f'theorem ok{idx} : {term} = true := by decide +kernel')
        bench([dict(path=p) for p in paths],kind+str(len(paths)),core,'\n'.join(body))
if __name__=='__main__':main()
