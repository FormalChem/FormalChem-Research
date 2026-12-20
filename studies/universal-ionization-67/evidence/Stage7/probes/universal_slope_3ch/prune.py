"""Backward elimination for the s=4 Lean-oriented certificate."""
from optimize import solve
from pathlib import Path
import json
import numpy as np
p=Path('candidate_4.0_3.json')
obj=json.loads(p.read_text())
terms=[(l,t,float(v)) for l,t,v,c in obj['terms']]
while len(terms)>5:
    k,c=solve(4.,3,terms)
    if k<.94105: break
    obj.update(sparse_sample=k,kappa=f'{np.floor((k-.00004)*100000)/100000:.5f}',
               terms=[[l,t,str(v),f'{a:.9f}'] for (l,t,v),a in zip(terms,c) if a>5e-10])
    Path('candidate_4.0_compact.json').write_text(json.dumps(obj,indent=2)+'\n')
    remove=min(range(len(c)),key=lambda i:c[i])
    terms.pop(remove)
    print(len(terms)+1,k,flush=True)
