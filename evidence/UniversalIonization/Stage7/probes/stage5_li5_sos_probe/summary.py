from common import *
def combine(roots,after,rows,yes,keep):
    final={}
    def walk(p):
        if p in yes:
            final[p]='sos' if rows[p]['needs_sos'] else 'tensor'
        elif p in after:final[p]=keep(p)
        else:walk(p+'0');walk(p+'1')
    for p in roots:walk(p)
    return final
def report():
    roots,n,l,m,a,z=data()
    rows={v['path']:v for v in map(json.loads,open(HERE/'lp.jsonl'))}
    sos={v['path']:v for v in map(json.loads,open(HERE/'sdp.jsonl'))}
    keep=lambda p:('old' if p in l else 'merged') if a[p]=='p12' else a[p]
    yes={p for p,r in rows.items() if r.get('needs_sos')==[]}
    rng=random.Random(20261213)
    subset=[rng.choice(roots[i:i+8]) for i in range(0,len(roots),8)]
    for rs in [roots,subset]:
        for subsetok in [set(),yes,yes|{p for p,r in sos.items() if r['accepted']},{p for p,r in rows.items() if 'needs_sos' in r}]:
            f=combine(rs,a,rows,subsetok,keep)
            print(len(rs),len(subsetok),len(f),Counter(f.values()))
    print('SDP',len(sos),sum(r['accepted'] for r in sos.values()))
if __name__=='__main__':report()
