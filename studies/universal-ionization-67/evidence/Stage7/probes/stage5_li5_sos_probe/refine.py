from optimize import *
from summary import combine
def parse(r):
    K,s,U,V=r['dual']
    return ([Q(x) for x in K],[Q(x) for x in s],*[[list(map(Q,t)) for t in M] for M in (U,V)]),[tuple(map(Q,z)) for z in r['planes']]
def refine(x,y,P,A,depth=0):
    if support.valid_pair(x,y,*P,*A):return '.'
    if depth==6:return
    if (x[1]-x[0])>=(y[1]-y[0]):
        m=sum(x)/2
        a=refine((x[0],m),y,P,A,depth+1)
        b=a and refine((m,x[1]),y,P,A,depth+1)
        if b:return 'x'+a+b
    else:
        m=sum(y)/2
        a=refine(x,(y[0],m),P,A,depth+1)
        b=a and refine(x,(m,y[1]),P,A,depth+1)
        if b:return 'y'+a+b
def main():
    t=time.monotonic();roots,n,l,m,a,z=data()
    rows={v['path']:v for v in map(json.loads,open(HERE/'lp.jsonl'))}
    ok={}
    for p,row in rows.items():
        if 'needs_sos' not in row:continue
        dual,planes=parse(row)
        slack,ang=score(n[p],dual,planes)
        if slack<0:raise ValueError(p)
        codes=[]
        for k,(i,j) in enumerate(geo.PAIRS):
            code=refine(n[p][i],n[p][j],planes[k],ang[k])
            if not code:break
            codes.append(code)
        if len(codes)==10:ok[p]=codes
    print(len(ok),len(rows),time.monotonic()-t,time.process_time(),flush=True)
    keep=lambda p:('old' if p in l else 'merged') if a[p]=='p12' else a[p]
    for lim in [0,1,2,4,8,16,32,64,640]:
        chosen={p for p,v in ok.items() if sum(c.count('.')-1 for c in v)<=lim}
        final=combine(roots,a,rows,chosen,keep)
        print(lim,len(final),Counter(final.values()),sum(sum(c.count('.')-1 for c in ok[p]) for p in final if p in ok),flush=True)
    (HERE/'refined.json').write_text(json.dumps(ok,separators=(',',':')))
if __name__=='__main__':main()
