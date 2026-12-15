"""Evaluate exact mixed derivative polynomials at a full-size real panel centre.

s = C*t^2/(A+B*t^2), z=s*u^2. Each row retains the signed powers of z
after factoring out (s/pi)^(3/2)*exp(-z); the remaining rational scale
includes the radius, Taylor factorials, and normalization by t and u.
"""
from math import factorial, gcd
from high_degree import TRACK, Q, S, F, Cover, derivatives, DEGREES
from anchors import arguments
import json
import sys

def row(g,i,j,poly,t,u,x,y):
    a,b,c,_=g
    w=F(b*t*t,a+b*t*t)
    s=F(c*t*t,(a+b*t*t)*Q)
    z=s*u*u
    deg=i+4
    # w and 1-w share one positive denominator.
    cs=[0]*(max(m for k,m in poly)+1)
    for (k,m),v in poly.items():
        cs[m]+=v*w.numerator**k*(w.denominator-w.numerator)**(deg-k)
    f=(x/t)**i*y**j/(8*Q*factorial(i)*factorial(j)*w.denominator**deg)
    f*=s**(j//2)*(1 if j%2 else u)
    den=f.denominator
    cs=[k*f.numerator for k in cs]
    common=gcd(den,*cs)
    den//=common
    cs=[k//common for k in cs]
    while len(cs)>1 and not cs[-1]:
        cs.pop()
    value=sum(v*z**k for k,v in enumerate(cs))/den
    lower=(value*S).__floor__()
    return '⟨['+','.join(map(str,cs))+f'],{den},{lower}⟩'

def emit(d,goal='1.0999',rank6=False,largest=False):
    from smaller import smaller
    prefix='rank6_' if rank6 else ''
    data=json.loads((TRACK/'cover'/f'{prefix}{goal}_d{d}.json').read_text())
    e=smaller(goal) if rank6 else Cover(d,goal).e
    # For each degree, prefer largest subtrees among the panels whose 24
    # centres are all below the clipping threshold.
    panels=sorted(enumerate(data['panels']),key=lambda x:-x[1][4].count('0'))
    for ix,(a,b,c,h,code) in panels:
        zs=list(arguments(e,(a+b)//2,(c+h)//2))
        if largest or goal!='1.0999' or max(zs)<128: break
    t,u,x,y=F(a+b,2*Q),F(c+h,2*Q),F(b-a,2*Q),F(h-c,2*Q)
    name='M1IntJetD'+str(d)
    if largest or goal!='1.0999':
        name+=('R6' if rank6 else 'R7')+'G'+goal.replace('.','')
    out=['import M1IntJet','set_option autoImplicit false','set_option Elab.async false',
         'set_option maxHeartbeats 100000000','set_option maxRecDepth 200000',
         'open PerdewSunSchurPSD.M1IntJet','namespace '+name,f'-- {goal} degree {d} panel {ix}']
    for k,(g,z) in enumerate(zip(e.gs,zs)):
        rows=[row(g,i,j,poly,t,u,x,y) for (i,j),poly in derivatives(g[3],d)]
        out+= [f'def g{k} : List Row := [\n'+',\n'.join(rows)+']',
               f'theorem ok{k} : check {z.numerator} {z.denominator} {len(rows)} g{k} = true := by decide +kernel']
    out.append('end '+name)
    path=TRACK/'proto'/(name+'.lean')
    path.write_text('\n'.join(out)+'\n')
    print(name,path.stat().st_size,ix,flush=True)
if __name__=='__main__':
    if sys.argv[1:]==['largest']:
        for d in [6,8]:
            emit(d,largest=True)
    elif sys.argv[1:]==['relaxed']:
        for rank6 in [False,True]:
            for goal in ['1.105','1.115']:
                for d in [4,6]:
                    emit(d,goal,rank6)
    else:
        for d in DEGREES:
            emit(d)
