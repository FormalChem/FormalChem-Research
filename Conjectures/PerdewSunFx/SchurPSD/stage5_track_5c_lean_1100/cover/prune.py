"""Check exact point obstructions to reducing the size of the given base block."""
from witness import Engine, F, Q, PROBE, NAME
from cover import groups,objective
from flint import arb, ctx
from itertools import combinations
import json

def point(e, gs, t, u):
    # Exact dyadic t,u, ignoring no terms. h is evaluated as a rational.
    def price(x):
        if x>=F(e.k[-1],Q):
            return F(0)
        i=next(i for i,y in enumerate(e.k) if F(y,Q)>x)
        j=i-1
        return (F(e.h[j],Q)*(e.k[i]-x*Q)+F(e.h[i],Q)*(x*Q-e.k[j]))/(e.k[i]-e.k[j])
    def as_ball(x):
        return arb(x.numerator)/x.denominator
    A=arb(0)
    for a,b,c,rows in gs:
        w=F(b*t*t,a+b*t*t)
        s=F(c*t*t,Q*(a+b*t*t))
        z=as_ball(s*u*u)
        # m! L_m^(1/2)(z), evaluated by its three-term recurrence.
        lag=[arb(1),arb(3)/2-z]
        for m in range(1,4):
            lag.append((2*m+arb(3)/2-z)*lag[-1]-m*(m+arb(1)/2)*lag[-2])
        rate=as_ball(s)/arb.pi()
        A+=rate*rate.sqrt()*(-z).exp()*sum(as_ball(F(q,Q)*w**i*(1-w)**j)*lag[m]
                                             for (i,j,m),q in rows.items())
    return (as_ball(price(u)+t**6*price(t*u)-t**3*(1-F(e.alpha,Q)*(1+t)*u))
            -as_ball(2*t*t*u)*A)

def prune(goal):
    w=json.loads(PROBE.read_text())['witnesses'][NAME]
    e=Engine(goal)
    for kind,n in [('rank',7),('width',4)]:
        for i in range(n):
            trial=dict(w)
            rows=[r.copy() for r in w['blocks'][0]['factors']]
            if kind=='rank':
                rows=rows[:i]+rows[i+1:]
            else:
                rows=[r[:1+3*i]+r[4+3*i:] for r in rows]
                trial['p']=w['p'][:i]+w['p'][i+1:]
            trial['blocks']=[dict(w['blocks'][0],factors=rows)]
            trial['c0']=str(sum(F(r[0])**2 for r in rows))
            gs=list(groups(trial))
            for t in [F(1),F(3,4),F(1,2),F(1,4),F(1,8)]:
                for j in range(1,193):
                    u=F(j,64)
                    gap=point(e,gs,t,u)
                    if gap<0:
                        print(goal,kind,i,str(objective(trial,e.h)),str(t),str(u),gap.str(12),flush=True)
                        break
                else:
                    continue
                break
            else:
                print(goal,kind,i,'UNDECIDED',flush=True)
if __name__=='__main__':
    ctx.prec=192
    for goal in ['1.0999','1.105','1.115']:
        prune(goal)
