"""Recount the accepted panel geometry and the exact exponential call sites."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt
import json
from cover import Engine, HOME, T, U, Q, PI, rate, mul, div, up
from emit import partitions, weight

def sampled_roots(intervals,gs):
    # The Lean interval checker validates both Newton inequalities. Verify that
    # it takes the tight branch for every scale present in the accepted cover.
    xs=set()
    for a,b,code in intervals:
        for g in gs:
            v=[(a,b)]
            if code:
                v.append(((a+b)//2,(a+b)//2))
            for l,h in v:
                s=rate(g,l)[0],rate(g,h)[1]
                w,z=div(s,(int(PI[0]*Q),int(PI[1]*Q)+1))
                xs.update([w*Q,z*Q-1])
    for x in xs:
        r=next(1<<j for j in range(128,169,8) if x<=1<<(2*j))
        for _ in range(16):
            r=(r+x//r)//2
        assert r==isqrt(x)
    return len(xs)

def recount(goal):
    path=HOME/'.work'/goal
    panels=json.loads((path/'cover.json').read_text())
    e=Engine(goal)
    e.tails()
    ends={}
    calls=set(e.tailrecord)
    total=len(e.tailrecord)
    for a,b,c,d,code in panels:
        assert T<=a<b<=Q and 0<=c<d<=U and (d-c)%512==(b-a)%512==0
        for x,sign in [(a,1),(b,-1)]:
            v=ends.setdefault(x,Counter())
            v[c]+=sign
            v[d]-=sign
        intervals=[(a,b,c,d)]
        if code:
            t,u=(a+b)//2,(c+d)//2
            intervals.append((t,t,u,u))
        for v,w,l,h in intervals:
            uu=l*l//Q,up(h*h,Q)
            for g in e.gs:
                z=mul((rate(g,v)[0],rate(g,w)[1]),uu)
                calls.update(z)
                total+=2
    # Signed boundary of all rectangles must equal that of the outer box.
    assert {x:{k:v for k,v in y.items() if v} for x,y in ends.items() if any(y.values())}=={
        T:{0:1,U:-1},Q:{0:-1,U:1}}
    info=json.loads((path/'summary.json').read_text())
    s=info['stats']
    assert len(calls)==s['unique_exp_arguments']
    assert total==s['exp_arguments']+s['tail_exp_arguments']
    assert s['taylor']+s['direct']==len(panels) and s['subleaves']==sum(z[-1].count('0') for z in panels)
    assert F(info['cost'])==e.cost
    info.pop('heights')
    s.update(exact_newton_roots=sampled_roots({(a,b,bool(code)) for a,b,c,d,code in panels},e.gs),
             positive_exp_evaluations=sum(x<128*Q for x in calls),
             constant_tail_enclosures=sum(x>=128*Q for x in calls),
             panels=len(panels),small_theta_floor='1/4294967296',
             normalized_boundary='[1/4294967296,1] x [0,64]',minimum_tail_gap_units=min(z[2] for z in e.tail))
    info['cost_margin']=str(F(goal)-e.cost)
    info['shards']=[{'panels':len(slab),'subleaves':sum(p[4].count('0') for p in slab),
                     'direct':sum(not p[4] for p in slab),'weight':sum(map(weight,slab))}
                    for slab in partitions(panels)]
    (path/'counted.json').write_text(json.dumps(info,allow_nan=False,indent=2)+'\n')
    print(goal,s['positive_exp_evaluations'],s['constant_tail_enclosures'],info['shards'][0],flush=True)

if __name__=='__main__':
    for goal in ['1.09985','1.105','1.115']:
        recount(goal)
