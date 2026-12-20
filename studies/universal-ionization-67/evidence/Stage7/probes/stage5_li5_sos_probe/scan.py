from integer import *
import time
def scan():
    start=time.monotonic()
    roots,n,l,m,a,z=data()
    rows={v['path']:v for v in map(json.loads,open(HERE/'lp.jsonl'))}
    keep=lambda p:('old' if p in l else 'merged') if a[p]=='p12' else a[p]
    accepted={p for p,r in rows.items() if r.get('needs_sos')==[]}
    final=combine(roots,a,rows,accepted,keep)
    choices=[p for p in final if final[p] in ('merged','tensor')]
    random.Random(20261213).shuffle(choices)
    checks=Counter()
    stats=Counter()
    minslack=Q(100)
    def check_bits(box,plane,ang,k,d,W):
        i,j=geo.PAIRS[k]
        l,h,L,H=[int(a*d) for a in box[i]+box[j]]
        g,b=ang
        q=math.lcm(g.denominator,b.denominator,W)
        u,v,m,g,b=[int(a*q) for a in (*plane,g,b)]
        xx=2*(l+h);yy=2*(L+H);rr=4*d
        boundP=(abs(m)*rr+abs(u)*xx+abs(v)*yy+(abs(g)+4*abs(b))*rr)*1024**2
        bound=((2*(xx**2+yy**2)+5*rr**2)*q*1024**2)**2*1024+4*(xx+yy)**2*1024*boundP**2
        stats['max_bound_bits']=max(stats['max_bound_bits'],bound.bit_length())
        if bound.bit_length()>=BITS:checks['overflow_pairs']+=1
        return 0,0
    k.intervals=check_bits
    k.merged=lambda p,l,m:merged(p,l,m) if p in m else parse(rows[p])
    for p in choices:
        dual,planes=k.merged(p,l,m)
        box=n[p]
        r=enrich(encode(p,n,l,m))
        const,ang=support.field(box,dual)
        slopes=[Q(-3)]*5
        for (i,j),(u,v,t),(g,b) in zip(geo.PAIRS,planes,ang):
            slopes[i]+=u;slopes[j]+=v;const+=t
            if not support.valid_pair(box[i],box[j],u,v,t,g,b):checks['pair_failure']+=1
        low=sum(Q(math.floor(GRID*geo.min_1d_q(i,*box[i],s)),GRID) for i,s in enumerate(slopes))
        slack=const+low-geo.TARGET
        if slack<0:checks['scalar_failure']+=1
        minslack=min(minslack,slack)
        checks['leaves']+=1
    print(checks,stats,time.process_time(),flush=True)
    out=dict(checks=dict(checks),stats=dict(stats),minslack=str(minslack),wall_s=time.monotonic()-start,cpu_s=time.process_time())
    (HERE/'scan.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':scan()
