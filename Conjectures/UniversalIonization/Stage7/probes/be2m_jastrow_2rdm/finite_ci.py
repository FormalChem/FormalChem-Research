"""Rational variational upper bound common to all three 12-spin-orbital SDPs."""
import json
import sys
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import numpy as np
from scipy.linalg import eigh

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'newtool_feshbach_be2m'))
from orbitals import ci_matrix

if __name__=='__main__':
    rows=[]
    m=20 if '--20' in sys.argv else 12
    prefix='' if m==12 else str(m)
    replay='--replay' in sys.argv
    saved=json.loads((ROOT/f'finite_ci{prefix}.json').read_text()) if replay else []
    for r in (25,12,16,20):
        ints=json.loads((ROOT/f'integrals{prefix}_R{r}.json').read_text())
        h,v=np.array(ints['h']),np.array(ints['v'])
        pairs=list(combinations(range(len(h)),2))
        for n in (6,5,4):
            mat,dets=ci_matrix(None,None,n,ints['mag'],spin_data=(h,v,pairs))
            assert (mat!=mat.T).nnz==0 and np.issubdtype(mat.dtype,np.integer)
            stored=next((row for row in saved if row['R']==r and row['N']==n),None)
            if replay:
                assert stored['determinant_masks']==dets
                y=np.array(stored['integer_trial'],dtype=object)
            elif m==12:
                val,vec=eigh(mat.toarray()/ints['scale'],subset_by_index=[0,0])
            else:
                from scipy.sparse.linalg import eigsh
                val,vec=eigsh(mat/ints['scale'],k=1,which='SA',tol=1e-12,
                              v0=np.random.default_rng(17).normal(size=mat.shape[0]))
            if not replay:
                y=np.rint(vec[:,0]*10**12).astype(np.int64).astype(object)
            coo=mat.tocoo()
            upper=F(sum(y[coo.row]*y[coo.col]*coo.data.astype(object)),ints['scale']*(y@y))
            err=(n*m+comb(n,2)*comb(m,2))*F(ints['max_entry_error'])
            if replay:
                assert upper+err==F(stored['physical_variational_upper'])
                rows.append(dict(R=r,N=n,physical_variational_upper=str(upper+err)))
                continue
            rows.append(dict(R=r,N=n,FCI_float=val[0],physical_variational_upper=str(upper+err),
                             determinant_masks=dets,integer_trial=list(y)))
            (ROOT/f'finite_ci{prefix}.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
    if replay:
        (ROOT/f'ci_replay{m}.json').write_text(json.dumps(rows,indent=2)+'\n')
    print([(x['R'],x['N'],float(F(x['physical_variational_upper']))) for x in rows])
