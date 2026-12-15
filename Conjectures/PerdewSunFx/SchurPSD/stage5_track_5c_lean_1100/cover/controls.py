"""Specialize the generic tensor positivity lemma to the exact shard matrices."""
from witness import TRACK
from math import comb
from high_degree import GOALS, DEGREES
import re

def name(g,d):
    return 'M1IntD'+str(d)+'G'+g.replace('.','')

def emit():
    out=['import M1IntBernsteinReal']
    for d in DEGREES:
        for g in GOALS:
            out.append('import '+name(g,d))
    out+=['set_option autoImplicit false','set_option maxRecDepth 8000',
          'set_option maxHeartbeats 2400000','noncomputable section',
          'open PerdewSunSchurPSD.M1IntCore','namespace PerdewSunSchurPSD.M1Controls']
    for d in DEGREES:
        base=name(GOALS[0],d)
        out.extend([f'theorem columns{d} (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :',
                    f'    positiveColumns x {d+1} {base}.T := by',
                    '  have h₀ := hx.1','  have h₁ := sub_nonneg.mpr hx.2'])
        for j in range(d+1):
            out+=['  constructor',
                  f'  · have h : 0 ≤ ({comb(d,j)}:ℝ)*x^{j}*(1-x)^{d-j} := by positivity',
                  '    refine le_trans h (le_of_eq ?_)',
                  f'    norm_num [{base}.T,evalZ,evalR,headZ]; ring']
        out+=['  trivial']
        for goal in GOALS:
            nm=name(goal,d)
            count=len(re.findall(r'theorem ok\d+ ',(TRACK/'proto'/(nm+'.lean')).read_text()))
            out.extend([f'theorem real_{nm} (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)',
                        '    (hy : y ∈ Set.Icc (0:ℝ) 1) :',
                        '    '+' ∧\n    '.join(f'0 ≤ evalTensor x y {nm}.p{i}' for i in range(count))+' := by',
                        f'  have ht : positiveColumns x {d+1} {nm}.T := columns{d} x hx',
                        f'  have hu : positiveColumns y {d+1} {nm}.T := columns{d} y hy',
                        '  exact ⟨'+',\n    '.join(f'tensor_sound ht hu {nm}.ok{i}' for i in range(count))+'⟩'])
    out.append('end PerdewSunSchurPSD.M1Controls')
    (TRACK/'proto/M1IntControls.lean').write_text('\n'.join(out)+'\n')
if __name__=='__main__':
    emit()
