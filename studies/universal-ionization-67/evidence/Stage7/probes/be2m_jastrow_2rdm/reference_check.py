"""Replay the input Sturm certificates needed for N=6 without invoking their writers."""
import json
import sys
from fractions import Fraction as F
from pathlib import Path
ROOT=Path(__file__).resolve().parent
REF=ROOT.parent/'newtool_feshbach_be2m'
sys.path.insert(0,str(REF))
from continuum import count,filling,aux,constant
from core_gap import trial,upper_sqrt

def main():
    unrestricted=json.loads((REF/'continuum.json').read_text())
    comp=json.loads((REF/'core_gap.json').read_text())
    out=[]
    for r in (12,16,20,25):
        g=next(x for x in unrestricted if x['R']==r and x['N']==6 and not x['core_hole_complement'])
        c=next(x for x in comp if x['R']==r and x['N']==6)
        floors=[[F(x) for x in ls] for ls in g['l_0_1_2_floors']]
        counts=[[count(6,r,F(0),l,v) for v in ls] for l,ls in enumerate(floors)]
        assert all(k<=j for ls in counts for j,k in enumerate(ls))
        cost=constant(aux(6,r))
        lower=filling(floors,6)-cost
        assert lower==F(g['twice_spin_bounds']['0'])
        e1=F(c['screened_s1_lower']); e2=F(c['screened_next_lower'])
        assert floors[0][0]>=e1 and min(floors[0][1],floors[1][0])>=e2
        hn,hs=trial(6,r)
        squared=(upper_sqrt((hn+8)/6)+upper_sqrt((hs-e1)/(e2-e1)))**2
        q=6*e2-(e2-e1)*(1+2*squared)-cost
        assert q==F(c['complement_lower'])
        out.append(dict(R=r,counts_by_l=counts,global_lower=str(lower),Q_lower=str(q),
                        h_nuclear_trial_upper=str(hn)))
    (ROOT/'reference_check.json').write_text(json.dumps(out,indent=2)+'\n')
    print([(x['R'],x['global_lower']) for x in out])


if __name__=='__main__':
    main()
