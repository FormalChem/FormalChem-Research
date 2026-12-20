"""Log-det interior optimization on a reduced subset of the overlapping smooth dictionary."""
from pathlib import Path
import argparse
import numpy as np
from scipy.linalg import cho_factor, cho_solve
from smooth import Shells,Compression,shell_ft,HERE


class Block:
    def __init__(self,o,ids,cond):
        self.o=o
        self.parts=[]
        d=o.d;n=o.n
        for j,block in enumerate(o.blocks):
            pos=np.flatnonzero((ids>=j*d.nr)&(ids<(j+1)*d.nr))
            if not len(pos): continue
            col=ids[pos]-j*d.nr
            for l,mat in block.items():
                B=mat[:,col]*cond[pos]
                self.parts.append((l,pos,B*(2 if l==0 else 1)))
        self.parts.append((0,np.array([len(ids)-1]),(o.stab*cond[-1])[:,None]))
        merged=[]
        for l in sorted({item[0] for item in self.parts}):
            at=[(i,b) for shift,i,b in self.parts if shift==l]
            indices=np.concatenate([i for i,b in at])
            if len(np.unique(indices))!=len(indices):raise ValueError('overlap of variables on a diagonal')
            merged.append((l,indices,np.column_stack([b for i,b in at])))
        self.parts=merged

    def value(self,x,gradient,H):
        n=self.o.n
        mat=np.zeros((n,n))
        for l,I,B in self.parts:
            i=np.arange(n-l);v=B@x[I]
            mat[i,i+l]+=v
            if l:mat[i+l,i]+=v
        ch=cho_factor(mat,lower=True,check_finite=False)
        val=-2*np.log(np.diag(ch[0])).sum()
        if gradient is None:return val
        Z=cho_solve(ch,np.eye(n),check_finite=False)
        for j,(l,I,B) in enumerate(self.parts):
            gradient[I]-=(1+(l!=0))*(Z.diagonal(l)@B)
            for k in range(j+1):
                s,J,C=self.parts[k]
                i=n-l;m=n-s
                G=Z[:i,:m]*Z[l:,s:]
                if s:G+=Z[:i,s:]*Z[l:,:m]
                if l:G*=2
                pair=B.T@(G@C)
                H[np.ix_(I,J)]+=pair
                if k!=j:H[np.ix_(J,I)]+=pair.T
        return val


def optimize(tag,source,phase_count,maxcols,cubic,enrich,seedids):
    z=np.load(HERE/(source+'.npz'))
    d=Shells(float(z['h']),int(z['nb']),int(z['radial']),14,cubic)
    x0=z['x']
    R=np.unique(np.r_[np.arange(0,.28,.0035),np.arange(.28,2.8,.009)])
    M=d.M(R)
    om=np.unique(np.r_[np.linspace(0,20,161),np.geomspace(20.1,1200,140)])
    ks=np.r_[0,np.linspace(.15,90,411),np.geomspace(91,1200,140)]
    diag=np.zeros((len(ks),d.n))
    diag[:,:d.nr]=shell_ft(ks,d.r,d.sig)
    diag[:,-1]=(d.rate**2/(d.rate**2+ks**2))**2
    diag*= (1+(ks/4)**2)[:,None]
    # Retain active radial atoms and neighbours of its largest energy contributors.
    imp=x0[:-1]*d.E[:-1]
    active=np.where(imp>1e-8)[0]
    order=list(active[np.argsort(-imp[active])])
    for i in np.argsort(-imp):
        if not imp[i]:break
        for v in (-1,1,-d.nr,d.nr):
            j=i+v
            if j>=0 and j<len(imp) and (abs(v)!=1 or i//d.nr==j//d.nr) and j not in order:
                order.append(j)
        if len(order)>=maxcols:break
    ids=np.r_[sorted(order[:maxcols]),d.n-1]
    Lall=np.vstack([d.A,M,-d.symbol(om),-diag])
    oracles=[Compression(d,phase=p/phase_count,order=7) for p in range(phase_count)]
    if seedids:
        ids=np.load(HERE/(seedids+'.npz'))['ids']
    elif enrich and 'tau' in z:
        bb=np.r_[np.ones(1+len(M)),np.zeros(len(om)+len(diag))]
        tau=float(z['tau'])
        rc=-d.E+Lall.T@(tau/np.maximum(bb-Lall@x0,1e-16))
        for o in oracles:
            Z=cho_solve(cho_factor(o.matrix(x0),lower=True),np.eye(o.n))*tau
            for j,part in enumerate(o.blocks):
                sec=slice(j*d.nr,(j+1)*d.nr)
                for l,A in part.items():rc[sec]-=2*Z.diagonal(l)@A
            rc[-1]-=Z.diagonal()@o.stab
        old=z['ids'];remain=np.setdiff1d(np.arange(d.n),old)
        selected=remain[np.argsort(rc[remain]/np.maximum(1,M[:,remain].max(axis=0)/2))[:enrich]]
        ids=np.unique(np.r_[old,selected])
        print('pricing smallest',min(rc),'negative omitted',sum(rc[remain]<-1e-7),'enriched',len(selected),flush=True)
    cond=1/np.maximum(1,M[:,ids].max(axis=0)/1.5)
    L=Lall[:,ids]*cond
    b=np.r_[np.ones(1+len(M)),np.zeros(len(om)+len(diag))]
    blocks=[Block(v,ids,cond) for v in oracles]
    cost=-d.E[ids]*cond
    x=np.full(len(ids),1e-10)
    x[-1]=.02
    def evaluate(x,deriv=False):
        sl=b-L@x
        if x.min()<=0 or sl.min()<=0:raise ValueError('linear cone')
        v=-np.log(sl).sum()-np.log(x).sum()
        G=H=None
        if deriv:
            U=L/sl[:,None];G=U.sum(axis=0)-1/x;H=U.T@U+np.diag(1/x**2)
        for blk in blocks:v+=blk.value(x,G,H)
        return v,G,H

    print('dictionary',len(ids),'total',d.n,'phases',phase_count,'starting',source,flush=True)
    tau0=.001
    if 'tau' in z and cubic==bool(z.get('cubic',False)):
        for frac in (.0001,.001,.01,.05,.25):
            cand=(1-frac)*x0[ids]/cond+frac*x
            try:evaluate(cand)
            except (ValueError,np.linalg.LinAlgError):continue
            x=cand;tau0=1e-6
            break
    for tau in np.geomspace(tau0,1e-9,12 if tau0==.001 else 7):
        for it in range(95):
            v,g,H=evaluate(x,True);g+=cost/tau
            diag_s=1/np.sqrt(H.diagonal())
            h=H*diag_s[:,None]*diag_s
            try:fact=cho_factor(h,lower=True,check_finite=False)
            except np.linalg.LinAlgError:fact=cho_factor(h+1e-11*np.eye(len(x)),lower=True,check_finite=False)
            dx=-diag_s*cho_solve(fact,diag_s*g,check_finite=False)
            slope=g@dx
            if -slope<.02:break
            step=min(1.,min(-.98*x[dx<0]/dx[dx<0],default=1.))
            for bt in range(60):
                y=x+step*dx
                try:
                    nv=evaluate(y)[0]
                    if nv-v+step*(cost@dx)/tau <= .01*step*slope:
                        x=y;break
                except (ValueError,np.linalg.LinAlgError):pass
                step*=.5
            else:break
        full=np.zeros(d.n);full[ids]=x*cond
        print('tau',tau,'steps',it,'E',d.E@full,'A',d.A@full,'M',max(M@full),
              'exp_mass',full[-1],flush=True)
        np.savez_compressed(HERE/(tag+'.npz'),x=full,h=d.h,nb=d.nb,radial=int(z['radial']),
                        E=d.E@full,A=d.A@full,ids=ids,tau=tau,r=d.r,sigma=d.sig,phase_count=phase_count,cubic=cubic)
    return full


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--source',default='overlap')
    ap.add_argument('--tag',default='positive_fit')
    ap.add_argument('--phases',type=int,default=2)
    ap.add_argument('--maxcols',type=int,default=360)
    ap.add_argument('--cubic',action='store_true')
    ap.add_argument('--enrich',type=int,default=0)
    ap.add_argument('--seedids',default='')
    q=ap.parse_args()
    optimize(q.tag,q.source,q.phases,q.maxcols,q.cubic,q.enrich,q.seedids)
