"""Reuse the Stage 6 four-electron ansatz, increasing its separation rank to two."""
import sys
import json
from pathlib import Path
from fractions import Fraction as F
PROBES=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PROBES/'stage6_li5_uncond_probe'))
from exact import trial, shared
from replay import replay

def anion():
    base=json.loads((PROBES/'stage6_li5_uncond_probe'/'results.json').read_text())['trials']['pair_product_9s7p4d']
    current=replay(base)
    assert current['positive_mass'] and current['agrees_fraction']
    rec=trial(shared([.5,4],[[4,5],[2,5],[0,4]]),2,10**9)
    checked=replay(rec)
    assert checked['positive_mass'] and checked['agrees_fraction']
    return dict(stage6_exact=current['energy'],trial=rec,
                gain_vs_lean_mHa=str(1000*(-F(374851,50000)-F(rec['energy']))),
                independent_integer_replay=True,lean_implementation='not_run')
if __name__=='__main__':
    print(float(F(anion()['gain_vs_lean_mHa'])))
