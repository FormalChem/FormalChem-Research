"""Replay upper/lower certificates without invoking any optimization solver.

Run with the installed Clarabel/SciPy interpreter (imports provide model types);
all final bounds and PSD decisions use integer/rational arithmetic. Invariant
equations are selected numerically only for ordering. They are integer linear
combinations of the exact Ward identities, regardless of the selection.
"""
import json
import sys
from fractions import Fraction as F
from rdm import ROOT,Model,LEVELS,decode
from rotations import RotationSolver


def replay(m,n):
    pref='' if m==12 else str(m)
    ints=json.loads((ROOT/f'integrals{pref}_R25.json').read_text())
    model=Model(m,ints['ell'],ints['mag'],n)
    rot=RotationSolver(model,ints['ell'],ints['mag'])
    results=[]
    for r in (12,16,20,25):
        ints=json.loads((ROOT/f'integrals{pref}_R{r}.json').read_text())
        obj=model.objective(ints); scale=ints['scale']
        err=F(n*m+model.trace*len(model.pairs))*F(ints['max_entry_error'])
        for level in LEVELS:
            files=[ROOT/f'{p}{m}_{level}_N{n}_R{r}.json' for p in ('rotation','barrier','subspace')]
            files=[p for p in files if p.exists()]
            for p in files:
                d=json.loads(p.read_text())
                blocks=[(size,mat) for nm,size,mat,_,_,_ in rot.small if nm in level]
                lo=model.dual(blocks,obj,scale,decode(d['dual_proposal_f64le_zlib_base85']),eq=rot.eq)-err
                assert lo==F(d['lower']),(p,float(lo),d['lower_Ha'])
                allblocks=[(size,mat) for nm,size,mat in model.blocks if nm in level]
                upper,mix=model.primal(allblocks,obj,scale,decode(d['primal_proposal_f64le_zlib_base85']))
                assert upper+err==F(d['rdm_upper']) and mix==F(d['primal_mix'])
                assert F(d['upper'])==min(upper+err,F(d['FCI_upper']))
                results.append(p.name)
    return results


if __name__=='__main__':
    m,n=map(int,sys.argv[1:3])
    results=replay(m,n)
    (ROOT/f'replay_{m}_N{n}.json').write_text(json.dumps(dict(verified=results),indent=2)+'\n')
    print(len(results),'replayed',m,n)
