"""Real specializations of the integer checks, retaining their exact scope."""
from high_degree import TRACK,DEGREES,F,S,Q
from witness import Engine
from cover import PI
from math import isqrt
import re,json

def real(v):
    return f'({v.numerator}/{v.denominator}:ℝ)'

def emit():
    lines=['import M1IntJetReal','import M1IntAnchors']
    lines += [f'import M1IntJetD{d}' for d in DEGREES]
    lines += ['set_option autoImplicit false','set_option maxHeartbeats 3000000',
              'set_option maxRecDepth 6000','noncomputable section',
              'open PerdewSunSchurPSD.M1IntJet PerdewSunSchurPSD.M1IntExp M1IntAnchors',
              'namespace PerdewSunSchurPSD.M1IntCentres']
    e=Engine('1.0999')
    rates=set()
    for d in DEGREES:
        nm=f'M1IntJetD{d}'
        src=(TRACK/'proto'/(nm+'.lean')).read_text()
        ix=int(re.search('panel (\\d+)',src)[1])
        a,b,c,h,_=json.loads((TRACK/'cover'/f'1.0999_d{d}.json').read_text())['panels'][ix]
        t,u=F(a+b,2*Q),F(c+h,2*Q)
        facts=[]
        for k,(a,b,c,_) in enumerate(e.gs):
            s=F(c*t*t,(a+b*t*t)*Q)
            z=s*u*u
            rates.add(s)
            facts.append(f'({nm}.g{k}.length = {(d+1)*(d+2)//2} ∧ ∀ r ∈ {nm}.g{k}, Encloses {z.numerator} {z.denominator} r)')
        lines += [f'theorem rows{d} :','    '+' ∧\n    '.join(facts)+' :=',
                  '  ⟨'+',\n    '.join(f'check_sound {nm}.ok{i}' for i in range(24))+'⟩']
    for i in range(0,32,8):
        rows=[]
        for j in range(i,i+8):
            x=f'Real.exp (-(item{j}.num/(item{j}.den:ℝ)))'
            rows.append(f'(readQ item{j}.lo ≤ {x} ∧ {x} ≤ readQ item{j}.hi)')
        lines += [f'theorem exp{i} :','    '+' ∧\n    '.join(rows)+' :=',
                  '  ⟨'+',\n    '.join(f'anchor_sound item{j} M1IntAnchors.ok{j}' for j in range(i,i+8))+'⟩']
    for i,s in enumerate(sorted(rates)):
        l=F(isqrt(int((s/PI[1])**3*S**2)),S)
        h=F(isqrt(int((s/PI[0])**3*S**2))+1,S)
        p=f'({real(s)} / Real.pi)^(3/2:ℝ)'
        lines.extend([f'theorem pref{i} : {real(l)} ≤ {p} ∧ {p} ≤ {real(h)} := by',
                      '  apply pref_enclosure <;> norm_num'])
    lines.append('end PerdewSunSchurPSD.M1IntCentres')
    (TRACK/'proto/M1IntCentres.lean').write_text('\n'.join(lines)+'\n')

if __name__=='__main__':
    emit()
