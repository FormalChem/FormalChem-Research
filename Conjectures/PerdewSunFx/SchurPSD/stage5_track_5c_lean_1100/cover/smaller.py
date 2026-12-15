"""Six-row candidate, with the saved contact cost applied to the profile."""
from high_degree import Cover, TRACK, Q, F, GOALS, DEGREES
from witness import NAME, PROBE, Engine
from cover import objective, groups, polys
from prune import point
from flint import ctx
import sys,json

def smaller(goal):
    e=Engine('1.09985')
    w=json.loads(PROBE.read_text())['witnesses'][NAME]
    rows=w['blocks'][0]['factors'][:-1]
    w['blocks'][0]['factors']=rows
    w['c0']=str(sum(F(r[0])**2 for r in rows))
    base=objective(w,e.h)
    pad=[int(Q/(1+F(x,Q)**4*32)) if x<8*Q else 0 for x in e.k]
    cost=objective(w,[a+b for a,b in zip(e.h,pad)])-base
    e.h=[a+int(F(99,100)*b*(F(goal)-base)/cost) for a,b in zip(e.h,pad)]
    e.goal=goal
    e.cost=objective(w,e.h)
    assert e.cost<F(goal)
    e.gs=list(groups(w))
    e.ds=[polys(g[3]) for g in e.gs]
    return e

if __name__=='__main__':
    degree=int(sys.argv[1])
    for goal in GOALS:
        e=smaller(goal)
        gap=point(e,e.gs,F(1),F(3,16))
        print('candidate',degree,goal,str(e.cost),'theta=1 u=3/16',gap,flush=True)
        if gap<0:
            continue
        cover=Cover(degree,goal,e)
        data=cover.run()
        data['witness']=NAME+'_without_last_row'
        path=TRACK/'cover'/f'rank6_{goal}_d{degree}.json'
        path.write_text(json.dumps(data,allow_nan=False,separators=(',',':'))+'\n')
