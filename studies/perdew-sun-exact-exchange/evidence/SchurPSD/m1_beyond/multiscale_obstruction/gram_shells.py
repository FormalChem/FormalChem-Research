"""Full-frequency primal SOS with signed marked sources supported on physical volume shells.

For each PSD direction v the physical source on mark a_i is a signed sum of normalized
shell indicators. The squared Fourier amplitude integrated over physical frequency
gives homogeneous PSD exactly on the whole frequency axis. Spatial nonnegativity is
imposed on the aggregated ratio slices, allowing interference of signed sources.
All radial pieces have r*p(r) polynomial of degree at most four. The optimization
below uses numerical row generation and is distinguished from a continuum certificate.
"""
import argparse
from pathlib import Path
from fractions import Fraction
import json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,vstack
from scipy.linalg import eigh
HERE=Path(__file__).resolve().parent
PI=np.pi

def overlap(r,a,b):
    t=a+b;dif=np.abs(a-b)
    safe=np.maximum(r,1e-100)
    lens=PI/12*np.maximum(t-r,0)**2*(r*r+2*r*t-3*dif*dif)/safe
    return np.where(r<=dif,4*PI/3*np.minimum(a,b)**3,lens)

def coulomb(a,b,c,d):
    # Angular average 1/max(r,s); split r-integral wherever the enclosed mass changes.
    out=np.zeros_like(a)
    n,w=np.polynomial.legendre.leggauss(5)
    vol1=(b-a)*(b*b+b*a+a*a);vol2=(d-c)*(d*d+d*c+c*c)
    for l,h in [(a,np.minimum(b,c)),(np.maximum(a,c),np.minimum(b,d)),(np.maximum(a,d),b)]:
        h=np.maximum(h,l)
        x=(h+l)[:,None]/2+(h-l)[:,None]/2*n
        y=np.clip(x,c[:,None],d[:,None])
        pot=(y**3-c[:,None]**3)/np.maximum(x,1e-100)+1.5*(d[:,None]**2-y**2)
        out+=(h-l)/2*((x*x*pot)@w)
    return out*3/(vol1*vol2)


class Physical:
    def __init__(self,ratio,n,leak):
        ref=json.loads((HERE.parent/'non_gram_obstruction/witness.json').read_text())
        b=np.array(ref['base_marks'])/ref['mark_denominator'];L=float(Fraction(ref['outer_radius']))
        r=(np.arange(len(b))+.5)*L/len(b)
        self.a=ratio**np.arange(n)
        rb=np.r_[0,np.interp(ratio**(np.arange(n-1)+.5),b[::-1],r[::-1]),L]
        # Use rational decimal radii for a possible exact spatial-polynomial verification.
        rb=np.round(rb,8);self.rb=rb
        vol=4*PI/3*np.diff(rb**3)
        mass=self.a**3*vol;mass/=mass.sum()
        self.mass=mass;self.n=n;self.ratio=ratio
        labels=[];shapes=[];initial=[]
        for i in range(n):
            choices=[(i,i+1)]
            if leak < 0:
                # Two alternate physical lengths and a shared interior ball on each mark.
                for j in (int(.55*i),min(n-1,int(1.65*i)+2),max(0,i-1),min(n-1,i+1)):
                    if (j,j+1) not in choices:choices.append((j,j+1))
                choices.append((0,max(2,n//5)))
            elif leak:
                for d in [1,-1,3,-3][:leak]:
                    j=i+d
                    if 0<=j<n:choices.append((j,j+1))
            for j,shape in enumerate(choices):
                labels.append(i);shapes.append(shape);initial.append(np.sqrt(mass[i]) if j==0 else 0.)
        self.start=np.array(initial);self.N=len(initial)
        self.left,self.right=np.triu_indices(self.N)
        aa,bb=self.left,self.right
        I=np.array(labels)
        self.m=I[bb]-I[aa]
        e=np.array(shapes);lo=rb[e[:,0]];hi=rb[e[:,1]]
        self.a0=lo[aa];self.b0=hi[aa];self.c0=lo[bb];self.d0=hi[bb]
        self.x=self.a[I[aa]];self.y=self.a[I[bb]]
        pref=np.sqrt(mass[I[aa]]*mass[I[bb]])*np.where(aa==bb,.5,1.)
        self.A=pref*(self.x+self.y)
        self.E=pref*coulomb(self.a0,self.b0,self.c0,self.d0)
        volu=4*PI/3*(hi-lo)*(hi*hi+hi*lo+lo*lo)
        self.constant=pref/(volu[aa]*volu[bb])
        self.trace=(aa==bb).astype(float)

    def spatial(self,r,sel,scale):
        R=r[:,None]/scale[sel]
        a,b,c,d=[z[sel] for z in [self.a0,self.b0,self.c0,self.d0]]
        T=overlap(R,b,d)-overlap(R,b,c)-overlap(R,a,d)+overlap(R,a,c)
        return T*self.constant[sel]

    def marginal(self,r):
        ids=slice(None);x,y=self.x,self.y
        return self.spatial(r,ids,x)*(x/y**3)+self.spatial(r,ids,y)*(y/x**3)

    def po(self,r):
        # A positive rescaling leaves the sign of a ratio slice unchanged.
        blocks=[]
        for m in range(self.n):
            ids=np.flatnonzero(self.m==m)
            b=self.spatial(r,ids,self.x)*(self.x[ids]/self.y[ids]**3)
            b*=self.ratio**(2.5*m)
            blocks.append(csr_matrix((b.ravel(),np.tile(ids,len(r)),np.arange(len(r)+1)*len(ids)),
                                    shape=(len(r),len(self.x))))
        return vstack(blocks,format='csr')

    def vectorize(self,v):
        return v[self.left]*v[self.right]

    def operator(self,f):
        M=np.zeros((self.N,self.N))
        M[self.left,self.right]=f
        return (M+M.T)/2


def solve(args):
    d=Physical(args.ratio,args.n,args.leak)
    r=np.unique(np.r_[0,np.geomspace(.0007,.1,24),np.linspace(.105,1.7,93),1.85,2.,2.25,2.7,3.,3.5,4.,4.8])
    rM=np.unique(np.r_[0,np.geomspace(.0005,.1,25),np.linspace(.104,1.7,120),2.,3.,4.8])
    L=vstack([csr_matrix(d.A[None,:]),csr_matrix(d.trace[None,:]),csr_matrix(d.marginal(rM)),-d.po(r)],format='csr')
    b=np.r_[1.,args.trace,np.ones(len(rM)),np.zeros(len(r)*d.n)]
    # A small numerical cut on tiny polynomial cancellation errors in exact zero overlaps.
    L.data[np.abs(L.data)<1e-13]=0;L.eliminate_zeros()
    vec=[d.start/np.linalg.norm(d.start)]
    P=d.vectorize(vec[0]);cols=[np.asarray(L@P).ravel()];goals=[d.E@P]
    active=np.arange(2+len(rM))
    print('marks',d.n,'sources',d.N,'rows',L.shape,'reference',d.E@P/(max(d.A@P,max(cols[0][2:2+len(rM)]))),
          flush=True)
    for it in range(args.rounds):
        C=np.column_stack(cols)
        for inner in range(40):
            res=linprog(-np.array(goals),A_ub=C[active],b_ub=b[active],bounds=(0,None),
                      options={'threads':1,'dual_feasibility_tolerance':2e-9,'primal_feasibility_tolerance':2e-9})
            if not res.success:raise ValueError(res.message)
            sl=C@res.x-b
            if sl.max()<2e-8:break
            bad=np.flatnonzero(sl>1e-8)
            active=np.unique(np.r_[active,bad[np.argsort(sl[bad])[-60:]]])
        y=-res.ineqlin.marginals
        dual=L[active].T@y-d.E
        ev,V=eigh(d.operator(dual),subset_by_index=[0,min(d.N-1,5)])
        pick=np.flatnonzero(ev < -1e-8)
        if it%10==0 or it==args.rounds-1 or not len(pick):
            weights=np.sum((np.array(vec)*res.x[:,None]).T[:,None,:]*np.array(vec).T[None,:,:],axis=2)
            coeff=weights[d.left,d.right]
            print('step',it,'E',d.E@coeff,'A',d.A@coeff,'min reduced cost',ev[0],
                  'positive_direction_count',sum(res.x>1e-12),'max_violation',sl.max(),flush=True)
            np.savez_compressed(HERE/(args.tag+'.npz'),ratio=d.ratio,n=d.n,leak=args.leak,rb=d.rb,
                       Q=weights,ray=np.array(vec)[res.x>0],weight=res.x[res.x>0],E=d.E@coeff,A=d.A@coeff,
                       pd_upper_mesh=-res.fun+args.trace*max(0,-ev[0]),iter=it,trace_cap=args.trace)
        if not len(pick) or it==args.rounds-1:break
        if len(cols)>240 and it%8==7:
            keep=np.r_[0,np.flatnonzero(res.x>1e-13),np.arange(max(1,len(cols)-60),len(cols))]
            keep=np.unique(keep)
            vec=[vec[i] for i in keep];cols=[cols[i] for i in keep];goals=[goals[i] for i in keep]
        directions=list(V[:,pick].T)
        if args.rotate and it%2==0:
            main=vec[int(np.argmax(res.x))] if len(vec)==len(res.x) else vec[0]
            for e in V[:,:min(2,len(pick))].T:
                for t in (-.35,-.06,.06,.35):
                    a=main+t*e
                    directions.append(a/np.linalg.norm(a))
        for v in directions:
            p=d.vectorize(v);vec.append(v.copy());cols.append(np.asarray(L@p).ravel());goals.append(d.E@p)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--ratio',type=float,default=.9);ap.add_argument('--n',type=int,default=30)
    ap.add_argument('--leak',type=int,default=2);ap.add_argument('--trace',type=float,default=9.)
    ap.add_argument('--rounds',type=int,default=160);ap.add_argument('--tag',default='signed_gram')
    ap.add_argument('--rotate',action='store_true')
    solve(ap.parse_args())
