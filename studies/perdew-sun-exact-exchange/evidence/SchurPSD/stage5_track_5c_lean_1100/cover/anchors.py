"""Exact centre arguments and directed integer repeated squaring."""
from witness import Q, F, up, TRACK, Engine
from functools import lru_cache
import json

S = 1 << 80
STEPS = 40
R = 1 << STEPS

def arguments(e,t,u):
    for x,y,z,_ in e.gs:
        yield F(z*t*t*u*u,(x*Q*Q+y*t*t)*Q**3)

@lru_cache(120000)
def envelope(x):
    a,b=x.numerator,x.denominator
    l,h=S*a//b,up(S*a,b)
    assert 0<=l<=h<=R*S
    lo = S-up(h,R)
    hi = S-l//R+up(l*l,S*R*R)
    for _ in range(STEPS):
        lo,hi=lo*lo//S,up(hi*hi,S)
    return lo,hi

def centers(e,data):
    return {x for a,b,c,d,code in data['panels'] if code
            for x in arguments(e,(a+b)//2,(c+d)//2)}

def emit(goal,d,count):
    source=TRACK/'cover'/f'{goal}_d{d}.json'
    xs=centers(Engine(goal),json.loads(source.read_text()))
    # Full-size batch, longest rational inputs first, no clipped anchors.
    zs=sorted((x for x in xs if x<128),
        key=lambda x:(x.numerator.bit_length()+x.denominator.bit_length(),x),reverse=True)
    name='M1IntAnchors'
    out=['import M1IntExp','set_option autoImplicit false','set_option Elab.async false',
         'set_option maxHeartbeats 100000000','set_option maxRecDepth 100000',
         'open PerdewSunSchurPSD.M1IntExp','namespace '+name]
    for i,x in enumerate(zs[:count]):
        a,b=x.numerator,x.denominator
        l,h=envelope(x)
        out.extend([f'def item{i} : Anchor := ⟨{a},{b},{l},{h}⟩',
                    f'theorem ok{i} : item{i}.check = true := by decide +kernel'])
    out.append('end '+name)
    (TRACK/'proto'/(name+'.lean')).write_text('\n'.join(out)+'\n')

if __name__=='__main__':
    emit('1.0999',10,32)
