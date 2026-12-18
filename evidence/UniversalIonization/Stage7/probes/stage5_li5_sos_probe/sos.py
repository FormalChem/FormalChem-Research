from optimize import *
from flint import fmpq_mpoly_ctx, fmpq
CTX=fmpq_mpoly_ctx.get(('x','y','t'))
X,Y,T=CTX.gens()
def rat(q):return fmpq(q.numerator,q.denominator)
def poly(box,ang,plane,k):
    i,j=geo.PAIRS[k]
    def sub(r,z):
        l,h=map(rat,r)
        return ((h+l)+(h-l)*z)/2
    x=sub(box[i],X); y=sub(box[j],Y)
    u,v,m=map(rat,plane);g,b=map(rat,ang)
    f=(x*x+y*y+rat(Q(5,2)))**2-(x*x+y*y-2*x*y*T)*(m+u*x+v*y-g*T+b*(3*T*T-1))**2
    return {tuple(int(i) for i in key):mpq(str(q)) for key,q in f.to_dict().items()}
def basis(d):
    return [e for e in product(range(d+1),repeat=3) if sum(e)<=d]
B=[basis(4)]+[basis(3)]*3
terms=basis(8);idx={e:i for i,e in enumerate(terms)}
def coords():
    for k,base in enumerate(B):
        for j,b in enumerate(base):
            for i,a in enumerate(base[:j+1]):
                t=tuple(x+y for x,y in zip(a,b))
                e=tuple(x+2*(h==k-1) for h,x in enumerate(t))
                yield k,i,j,idx[t],idx[e] if k else -1
coords=list(coords())
def setup():
    M=np.zeros((len(coords)+1,len(terms)))
    for r,(k,i,j,t,e) in enumerate(coords,1):
        M[r,t]=-1 if i==j else -math.sqrt(2)
        if e>=0:M[r,e]=-M[r,t]
        if i==j:M[0]-=M[r]
    cones=[clarabel.ZeroConeT(1)]+[clarabel.PSDTriangleConeT(len(b)) for b in B]
    settings=clarabel.DefaultSettings();settings.verbose=False;settings.max_threads=1
    settings.max_iter=55;settings.time_limit=4
    return clarabel.DefaultSolver(sp.csc_matrix((len(terms),len(terms))),np.ones(len(terms)),sp.csc_matrix(M),np.r_[1.,np.zeros(len(coords))],cones,settings)
def ldl(A):
    piv=[]
    for i in range(len(A)):
        d=A[i][i]
        if d<=0:return None
        piv.append(d)
        for j in range(i+1,len(A)):
            q=A[i][j]/d
            for k in range(j,len(A)):A[j][k]-=q*A[i][k]
    return min(piv)
def certify(solver,f):
    target=[f.get(t,mpq(0)) for t in terms]
    scale=max(map(abs,target))
    solver.update(q=np.array([float(x/scale) for x in target]))
    sol=solver.solve()
    info=dict(status=str(sol.status),min_eig_est=sol.obj_val,iterations=sol.iterations,seconds=sol.solve_time)
    if not math.isfinite(sol.obj_val) or sol.obj_val<=0:return info,None
    # z[0] is the negative objective, add the identity shift to the PSD dual blocks.
    for D in (10**10,10**14):
        R=target.copy();mats=[[[mpq(0)]*len(b) for _ in b] for b in B]
        fix={}
        for z,(k,i,j,t,e) in zip(sol.z[1:],coords):
            v=(z-sol.z[0]) if i==j else z/math.sqrt(2)
            a=mpq(round(v*D),D)*scale
            mats[k][i][j]=a
            w=1 if i==j else 2
            R[t]-=a*w
            if e>=0:R[e]+=a*w
            else:fix[t]=(i,j,w)
        for t,(i,j,w) in fix.items():mats[0][i][j]+=R[t]/w
        rem=target.copy()
        for k,i,j,t,e in coords:
            v=mats[k][i][j]*(1 if i==j else 2)
            rem[t]-=v
            if e>=0:rem[e]+=v
        if any(rem):raise ValueError('identity')
        pivots=[ldl([r[:] for r in A]) for A in mats]
        if all(pivots):
            info.update(denominator=D,min_pivot=float(min(pivots)),identity=True)
            return info,[str(mats[k][i][j]) for k,i,j,t,e in coords]
    return info,None
def run():
    start=time.monotonic()
    roots,n,l,m,a,z=data()
    rows=[json.loads(line) for line in open(HERE/'lp.jsonl')]
    jobs=[r for r in rows if r['sample'] and r.get('needs_sos')]
    random.Random(20261213).shuffle(jobs)
    prior=HERE/'sdp.jsonl'
    completed={json.loads(line)['path'] for line in prior.read_text().splitlines()} if prior.exists() else set()
    jobs=[r for r in jobs if r['path'] not in completed]
    solver=setup()
    print(len(jobs),len(coords),flush=True)
    with (HERE/'sdp.jsonl').open('a') as out,gzip.open(HERE/'gram.jsonl.gz','at') as wit:
        for row in jobs:
            p=row['path']; K,s,U,V=row['dual']
            dual=([Q(x) for x in K],[Q(x) for x in s],*[ [list(map(Q,r)) for r in M] for M in (U,V)])
            planes=[tuple(map(Q,r)) for r in row['planes']]
            slack,ang=score(n[p],dual,planes)
            if slack<0:raise ValueError('radial')
            ok=True;calls=[]
            for k in row['needs_sos']:
                f=poly(n[p],ang[k],planes[k],k)
                info,cert=certify(solver,f)
                calls.append(dict(info,pair=k,exact=bool(cert)))
                if not cert:
                    ok=False;break
                print(json.dumps([p,k,cert],separators=(',',':')),file=wit)
            print(json.dumps(dict(path=p,calls=calls,accepted=ok)),file=out,flush=True)
            print(len(calls),ok,round(time.monotonic()-start,2),calls[-1],flush=True)
            if time.monotonic()-start>320:break
    print('done',time.monotonic()-start,time.process_time())
if __name__=='__main__':run()
