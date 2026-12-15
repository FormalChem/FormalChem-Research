from other import *
from forest import integer_bernstein,verify_chunk
from sos import coords,idx,B,poly,ldl,mpq
from refine import parse
def main():
    start=time.monotonic()
    roots,n,l,m,a,z=data()
    rows={v['path']:v for v in map(json.loads,open(HERE/'lp.jsonl'))}
    keep=lambda p:('old' if p in l else 'merged') if a[p]=='p12' else a[p]
    final=combine(roots,a,rows,{p for p,r in rows.items() if r.get('needs_sos')==[]},keep)
    geo.bernstein_nonneg=integer_bernstein
    items=[];stats=Counter();failed=[]
    for p,kind in final.items():
        if kind in ('merged','tensor'):continue
        payload=l[p][1] if p in l else l[m[p][2]][1]
        if kind=='old':
            try:prior.emit_compact(n[p],payload,0,stats,'packed')
            except ValueError as exc:failed.append([p,str(exc)])
            kind='p12'
        items.append((n[p],p,kind,payload))
    num,bound,counts,_=verify_chunk(items)
    print(num,bound,counts,stats,failed,flush=True)
    accepted={v['path']:v for v in map(json.loads,open(HERE/'sdp.jsonl')) if v['accepted']}
    present=set()
    with gzip.open(HERE/'gram.jsonl.gz','rt') as stream:
        for line in stream:
            p,k,xyz=json.loads(line)
            if len(xyz)!=len(coords):raise ValueError('Gram length')
            dual,planes=parse(rows[p])
            ang=support.field(n[p],dual)[1]
            f=poly(n[p],ang[k],planes[k],k)
            rem=[mpq(0)]*len(idx)
            for e,v in f.items():rem[idx[e]]=v
            mats=[[[mpq(0)]*len(b) for _ in b] for b in B]
            for x,(h,i,j,t,e) in zip(xyz,coords):
                q=mpq(x);mats[h][i][j]=q
                v=q*(1 if i==j else 2)
                rem[t]-=v
                if e>=0:rem[e]+=v
            if any(rem) or not all(ldl(M) for M in mats):raise ValueError((p,k))
            present.add((p,k))
    for p,r in accepted.items():
        dual,planes=parse(rows[p])
        const,ang=support.field(n[p],dual)
        s=[Q(-3)]*5
        for k,((i,j),(u,v,t),(g,b)) in enumerate(zip(geo.PAIRS,planes,ang)):
            const+=t;s[i]+=u;s[j]+=v
            if (p,k) not in present and not support.valid_pair(n[p][i],n[p][j],u,v,t,g,b):raise ValueError((p,k))
        if const+sum(geo.min_1d_q(i,*n[p][i],s[i]) for i in range(5))<geo.TARGET:raise ValueError(p)
    out=dict(old_replay_tiers=counts,old_replay_min_bound=bound,packed_input_stats=stats,packed_input_failures=failed,gram_pairs_replayed=len(present),sos_boxes_replayed=len(accepted),wall_s=time.monotonic()-start,cpu_s=time.process_time())
    (HERE/'replay.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__':main()
