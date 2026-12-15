"""Lift each full-size rational centre check to a quantified real enclosure."""
from witness import TRACK
import re

src=TRACK/'proto'
files=sorted(src.glob('M1IntJetD*R*G*.lean'))
out=['import M1IntJetReal']+['import '+p.stem for p in files]
out+=['set_option autoImplicit false','set_option maxRecDepth 6000','set_option maxHeartbeats 2400000',
      'noncomputable section','open PerdewSunSchurPSD.M1IntJet','namespace PerdewSunSchurPSD.M1IntSampleRows']
for p in files:
    nm=p.stem
    rows=re.findall(r'^theorem ok(\d+) : check (\d+) (\d+) (\d+) g\d+ = true',p.read_text(),re.M)
    assert len(rows)==24
    facts=[f'({nm}.g{k}.length = {n} ∧ ∀ r ∈ {nm}.g{k}, Encloses {a} {b} r)' for k,a,b,n in rows]
    out+=[f'theorem real_{nm} :','    '+' ∧\n    '.join(facts)+' :=',
          '  ⟨'+',\n    '.join(f'check_sound {nm}.ok{k}' for k,a,b,n in rows)+'⟩']
out.append('end PerdewSunSchurPSD.M1IntSampleRows')
(src/'M1IntSampleRows.lean').write_text('\n'.join(out)+'\n')
