from other import *
from forest import integer_bernstein
def high_grid(box,payload):
    den=10**6
    def q(x):
        if isinstance(x,list):return [q(t) for t in x]
        return None if x is None else Q(round(Q(x)*den),den)
    return {k:q(v) for k,v in payload.items()},den
def main():
    roots,n,l,m,a,z=data()
    geo.bernstein_nonneg=integer_bernstein
    prior.input_grid=high_grid
    body=['open W4Ionization.LithiumDianion.Fast',*old.header('Core')[3:],prior.PACKED]
    fail=[p for p,msg in json.loads((HERE/'replay.json').read_text())['packed_input_failures']] if (HERE/'replay.json').exists() else sys.argv[1:]
    paths=fail+[p for p in json.loads((HERE/'old10.json').read_text())['paths'] if p not in fail][:10-len(fail)]
    stats=Counter()
    for i,p in enumerate(paths):
        body.extend(prior.emit_compact(n[p],l[p][1],i,stats,'packed'))
        body.append(f'theorem ok{i} : checkLeaf compact{i}Box compact{i}Leaf = true := by decide +kernel')
    print(stats,flush=True)
    bench([dict(path=p) for p in paths],'fallback10',FAST.read_text()+'\nnamespace Probe\ndef marker : Nat := 1\nend Probe\n','\n'.join(body))
if __name__=='__main__':main()
