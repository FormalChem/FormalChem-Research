"""Refit a sparse harmonic dictionary, with frequencies up to 155 in log radius."""
import argparse
from pathlib import Path
import numpy as np
import json
from optimize import solve

def run(s):
    source=min(Path('.').glob('candidate_*_3.json'),key=lambda p:abs(float(p.name.split('_')[1])-s))
    obj=json.loads(source.read_text())
    terms=[(l,t,float(v)) for l,t,v,c in obj['terms']]
    for l in range(3):
        for w in list(np.arange(9,69,1.5))+list(np.arange(68,155,2.5)):
            terms.append((l,'cos',float(w)))
        if l>0:
            terms.extend((l,'exp',w) for w in [abs(s-1-2*l),s+1+2*l,3.,6.,10.,24.])
    terms=list(dict.fromkeys(terms))
    k,c=solve(s,3,terms)
    active=[t for t,a in zip(terms,c) if a>1e-7]
    # Collapse nearby cosine atoms; keep isolated active harmonics.
    for distance in (2.25,3.5,5.):
        compact=[]
        for l in range(3):
            group=[]
            for f,a in sorted([(f,w) for (ch,t,f),w in zip(terms,c) if ch==l and t=='cos' and w>1e-7]):
                if group and f-group[-1][0]>distance:
                    compact.append((l,'cos',round(sum(v*w for v,w in group)/sum(w for _,w in group),4)))
                    group=[]
                group.append((f,a))
            if group: compact.append((l,'cos',round(sum(v*w for v,w in group)/sum(w for _,w in group),4)))
        compact += [t for t in active if t[1]=='exp']
        v,weights=solve(s,3,compact)
        dest=Path(f'candidate_{s}_extended.json')
        if dest.exists() and json.loads(dest.read_text())['sparse_sample']>=v:continue
        obj={'s':str(s),'channels':3,'dense_sample':k,'sparse_sample':v,
             'kappa':f'{np.floor((v-.00009)*100000)/100000:.5f}',
             'terms':[[l,t,str(f),f'{w:.9f}'] for (l,t,f),w in zip(compact,weights) if w>1e-8]}
        dest.write_text(json.dumps(obj,indent=2)+'\n')
        print(s,v,obj['kappa'],len(obj['terms']),flush=True)
if __name__=='__main__':
    import sys
    for a in sys.argv[1:]:run(float(a))
