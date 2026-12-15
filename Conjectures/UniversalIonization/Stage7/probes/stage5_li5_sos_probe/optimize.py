from common import *
import numpy as np, clarabel, scipy.sparse as sp
from gmpy2 import mpq
from functools import lru_cache
from itertools import product
@lru_cache(maxsize=2048)
def pts(i,lo,hi):
    k={lo,hi,*[x for x in geo.KN if lo<x<hi]}
    if i<2 and lo<geo.B_MOM[i]<hi:k.add(geo.B_MOM[i])
    return [(float(r),float(geo.min_1d_q(i,r,r,Q(-3)))) for r in sorted(k)]
def optimize(box,dual,init):
    const,ang=support.field(box,dual)
    # max sum(intercepts)+sum(radial lower bounds), sampled necessary constraints
    v=np.linspace(0,1,7)
    r=np.array([[float(l)*(1-x)+float(h)*x for x in v] for l,h in box])
    x=r[propose.I,:,None,None]; y=r[propose.J,None,:,None]
    t=np.linspace(-1,1,129)
    g,b=np.array(ang,float).T[:,:,None,None,None]
    f=(x*x+y*y+2.5)/np.sqrt(np.maximum(x*x+y*y-2*x*y*t,1e-30))+g*t-b*(3*t*t-1)
    k=f.argmin(-1)[...,None]
    a,c,e=[np.take_along_axis(f,(k+j).clip(0,128),-1)[...,0] for j in (-1,0,1)]
    minima=c-np.where((k[...,0]>0)&(k[...,0]<128),(a-e)**2/(8*np.maximum(1e-15,a+e-2*c)),0)
    rows=[];rhs=[]
    for ij,(i,j) in enumerate(geo.PAIRS):
        A=np.zeros((49,35));A[:,ij]=np.repeat(r[i],7);A[:,10+ij]=np.tile(r[j],7);A[:,20+ij]=1
        rows.append(A);rhs.extend(minima[ij].ravel())
    for i,(l,h) in enumerate(box):
        for z,d in pts(i,l,h):
            A=np.zeros((1,35));A[0,30+i]=1
            for k,(a,b) in enumerate(geo.PAIRS):
                if a==i:A[0,k]=-z
                if b==i:A[0,10+k]=-z
            rows.append(A);rhs.append(d)
    A=sp.csc_matrix(np.vstack(rows))
    settings=clarabel.DefaultSettings();settings.verbose=False;settings.max_threads=1
    center=np.array(init,float).T.ravel()
    reg=np.r_[np.full(20,0.001),np.zeros(15)]
    cost=np.r_[np.zeros(20),-np.ones(15)]-reg*np.r_[center,np.zeros(5)]
    result=clarabel.DefaultSolver(sp.diags(reg,format="csc"),cost,A,np.array(rhs),[clarabel.NonnegativeConeT(len(rhs))],settings).solve()
    sol=np.array(result.x)
    if not np.isfinite(sol).all():return -1,[]
    planes=[tuple(Q(round(float(v)*10**6),10**6) for v in row) for row in sol[:30].reshape(3,10).T]
    return float(const)+sol[20:].sum()-38.5,planes
def score(box,dual,planes):
    const,ang=support.field(box,dual)
    slope=[Q(-3)]*5
    for (i,j),(u,v,m) in zip(geo.PAIRS,planes):
        slope[i]+=u;slope[j]+=v;const+=m
    return const+sum(geo.min_1d_q(i,*box[i],s) for i,s in enumerate(slope))-TARGET,ang
def process(p,box,dual,init):
    orig,_=score(box,dual,init)
    lp,planes=optimize(box,dual,init)
    row=dict(path=p,initial=float(orig),lp=lp)
    if lp<=0:return row
    slack,ang=score(box,dual,planes)
    row['slack']=float(slack)
    if slack<=0:return row
    # Each pair receives 1/11 of available excess, remainder left as strict slack.
    loss=slack*10**7//11
    planes=[(u,v,m-Q(loss,10**7)) for u,v,m in planes]
    fails=[]
    for k,((i,j),(g,B),(u,v,m)) in enumerate(zip(geo.PAIRS,ang,planes)):
        if not support.valid_pair(box[i],box[j],u,v,m,g,B):fails.append(k)
    row.update(dual=dual,planes=planes,needs_sos=fails)
    return row
def main():
    t=time.monotonic();roots,n,l,m,a,z=data()
    seed={p:p for p,(k,w) in l.items() if k=='p12'}
    for p in sorted(n.keys()-l.keys(),key=len,reverse=True):
        seed[p]=min((seed[x] for x in (p+'0',p+'1') if seed.get(x)),key=len,default=None)
    def s(p):
        if seed[p]:
            c=geo.decode_cert(l[seed[p]][1])
            return c['K'],c['s'],c['U'],c['V']
    active=[]
    def visit(p):
        if p in a:return
        active.append(p);visit(p+'0');visit(p+'1')
    rng=random.Random(20261213)
    subset=[rng.choice(roots[i:i+8]) for i in range(0,len(roots),8)]
    for p in subset:visit(p)
    ns=len(active)
    for p in roots:
        if p not in subset:visit(p)
    print(len(active),ns,flush=True)
    with (HERE/'lp.jsonl').open('w') as out:
        for k in range(0,len(active),24):
            paths=active[k:k+24]
            for p,(dual,init) in zip(paths,propose.candidates([n[p] for p in paths],[s(p) for p in paths])):
                row=process(p,n[p],dual,init);row['sample']=p in active[:ns]
                print(json.dumps(row,default=str,separators=(',',':')),file=out)
            out.flush()
            if k%240==0:print(k,round(time.monotonic()-t,2),flush=True)
    print('done',time.monotonic()-t,time.process_time())
if __name__=='__main__':main()
