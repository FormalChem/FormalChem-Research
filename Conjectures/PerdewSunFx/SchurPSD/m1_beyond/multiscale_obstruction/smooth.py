"""Optimize nonnegative adaptive heat shells with continuous log-label bins.

Each off-diagonal label has a probability density constant on one log-label interval.
In log-unitary coordinates a physical annular indicator is exp(3x/2) times a constant.
Integrate its exact overlap with each shifted indicator. Separate zero-frequency symbols
test the entire negative end of logarithmic frequency in the long-window limit.
Only finite necessary constraints are used in optimization.
"""
from pathlib import Path
import argparse
import sys
import numpy as np
from scipy.special import roots_legendre, erf
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack
from scipy.linalg import eigh
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'non_gram_obstruction'))
from primal import shell_ft,shell_value


class Shells:
    def __init__(self,h,nb,radial,order=8,cubic=False):
        self.cubic=cubic
        self.h=h
        self.nb=nb
        n,w=roots_legendre(order)
        self.nodes=(1+n)/2
        self.w=w/2
        self.s=[np.zeros(1),*((j+self.nodes)*h for j in range(nb))]
        self.ws=[np.ones(1)]+[self.w]*nb
        self.r=np.r_[0,np.geomspace(.006,.12,12),np.linspace(.145,1.65,radial),1.8,2.,2.25,2.55]
        # Broad enough to overlap at large radii, while retaining the small-radius core.
        self.sig=.002+.038*self.r
        if radial == 0:
            radii=[0.]
            while radii[-1] < 2.55:
                radii.append(radii[-1]*1.06+.003)
            self.r=np.array(radii)
            self.sig=.0037+.081*self.r
        self.nr=len(self.r)
        inv=np.divide(erf(self.r/(np.sqrt(2)*self.sig)),self.r,
                      where=self.r!=0,out=np.sqrt(2/np.pi)/self.sig)
        self.scale=np.exp(3*np.r_[0,(np.arange(nb)+.5)*h])
        if cubic:
            self.scale=np.ones(nb+1)
            for j in range(1,nb+1):
                nodes,weights=self.label_quadrature(j,1,self.nodes,self.w)
                self.s[j]=nodes
                self.ws[j]=weights
        self.n=(1+nb)*self.nr+1
        self.rate=6.
        self.A=np.r_[np.repeat([(w@((1+np.exp(-s))*np.exp(-3*s)))*sc
                       for s,w,sc in zip(self.s,self.ws,self.scale)],self.nr),2.]
        self.E=np.r_[np.concatenate([(w@np.exp(-3*s))*sc*inv
                       for s,w,sc in zip(self.s,self.ws,self.scale)]),self.rate/2]

    def label_quadrature(self,j,div,nodes,weights):
        lo=max(0,(j-3)*div) if self.cubic else (j-1)*div
        hi=(j+1)*div if self.cubic else j*div
        z=(np.arange(lo,hi)[:,None]+nodes).ravel()/div
        w=np.tile(weights,hi-lo)/div
        if self.cubic:
            center=j-1
            def spline(x):
                a=np.abs(x)
                return np.where(a<1,(4-6*a*a+3*a**3)/6,np.maximum(2-a,0)**3/6)
            w*=np.exp((3.5*z-.5*center)*self.h)*(spline(z-center)+spline(z+center))
        return z*self.h,w

    def M(self,rs):
        base=shell_value(rs,self.r,self.sig)
        blocks=[]
        for s,w,scale in zip(self.s,self.ws,self.scale):
            th=np.exp(-s)
            b=base*w.sum()
            for t,v in zip(th,w):
                b+=v*t**4*shell_value(rs/t,self.r,self.sig)
            blocks.append(b*scale)
        return np.column_stack([*blocks,self.rate**3/(4*np.pi)*np.exp(-self.rate*rs)])

    def symbol(self,omega):
        blocks=[]
        for j,scale in enumerate(self.scale):
            if j==0:
                v=np.ones(len(omega))
            elif self.cubic:
                v=np.exp(-.5*(j-1)*self.h)*np.cos(omega*(j-1)*self.h)*np.sinc(omega*self.h/(2*np.pi))**4
            else:
                z=-3.5+1j*omega
                v=(np.exp(z*((j-1)*self.h))*np.expm1(z*self.h)/(z*self.h)).real
            blocks.append(np.repeat((2*scale*v)[:,None],self.nr,axis=1))
        return np.column_stack([*blocks,2*np.ones(len(omega))])


class Compression:
    def __init__(self,d,phase=0.,div=1,order=5,kmax=620.,kmin=.07):
        h=d.h/div
        self.edges=np.exp(h*(phase+np.arange(np.floor(np.log(kmin)/h),np.ceil(np.log(kmax)/h)+1)))
        a=self.edges[:-1];n=len(a)
        self.n=n
        zn,wn=roots_legendre(order)
        zn=(zn+1)/2
        wn=wn/2
        # Congruence by g improves sensitivity to weak high-frequency modes.
        self.g=np.sqrt(1+(a*np.exp(h/2)/5)**2)
        self.blocks=[]
        def integ(s,l,j,weight):
            lo=max(0.,l*h-s); hi=min(h,(l+1)*h-s)
            if hi<=lo+1e-15: return
            x=lo+(hi-lo)*zn
            ks=(a[:n-l,None]*np.exp(x)).ravel()
            # Division by the product of annular L2 norms introduces exp(-3*l*h/2).
            constant=(weight*np.exp(-2*s-1.5*l*h)*3*(hi-lo)/np.expm1(3*h))
            v=(np.exp(3*x)*wn)*constant
            ft=shell_ft(ks,d.r,d.sig).reshape(n-l,order,d.nr)
            val=np.einsum('oqr,q->or',ft,v)*d.scale[j]
            b=self.blocks[j]
            if l in b:b[l]+=val
            else:b[l]=val
        for j in range(len(d.s)):
            self.blocks.append({})
            if j==0:
                integ(0,0,0,1.)
            else:
                ss,weights=d.label_quadrature(j,div,zn,wn)
                for s,w in zip(ss,weights):
                    l=int(np.floor(s/h))
                    integ(s,l,j,w)
                    integ(s,l+1,j,w)
        for block in self.blocks:
            for l,mat in block.items():
                mat*=(self.g[:n-l]*self.g[l:])[:,None]
        ks=a[:,None]*np.exp(zn*h)
        self.stab=(self.g**2*2)*((d.rate**2/(d.rate**2+ks**2))**2@(3*h*wn*np.exp(3*zn*h)/np.expm1(3*h)))
        self.d=d

    def matrix(self,x):
        n=self.n
        H=np.diag(self.stab*x[-1])
        weights=x[:-1].reshape(-1,self.d.nr)
        for row,block in zip(weights,self.blocks):
            for l,mat in block.items():
                i=np.arange(n-l)
                y=mat@row
                H[i,i+l]+=y
                H[i+l,i]+=y
        return H

    def cuts(self,V):
        # Return one homogeneous quadratic row per column of V.
        n=self.n
        groups=[]
        for block in self.blocks:
            forms=0.
            for l,mat in block.items():
                forms=forms+2*(V[:n-l]*V[l:]).T@mat
            groups.append(forms)
        return np.column_stack([*groups,(V**2).T@self.stab])

    def profiles(self,V):
        norm=np.sqrt(np.diff(self.edges**3)/(6*np.pi**2))
        return V.T*self.g/norm


def optimize(opt):
    d=Shells(opt.h,opt.nb,opt.radial,12,opt.cubic)
    rr=np.unique(np.r_[np.linspace(0,.18,37),np.linspace(.18,2.8,191)])
    dense=np.unique(np.r_[np.linspace(0,.22,221),np.linspace(.22,3,695)])
    M=d.M(dense)
    om=np.unique(np.r_[np.linspace(0,10,61),np.geomspace(10.1,800,110)])
    L=np.vstack([d.A,d.M(rr),-d.symbol(om)])
    b=np.r_[np.ones(1+len(rr)),np.zeros(len(om))]
    oracles=[Compression(d,0.,1),Compression(d,.5,1)]
    # Diagonal multiplier positivity is necessary for atomless off-diagonal labels
    # by testing on arbitrarily narrow log-frequency intervals.
    ks=np.unique(np.r_[0,np.linspace(.25,80,256),np.geomspace(81,1100,97)])
    diag=np.zeros((len(ks),d.n))
    diag[:,:d.nr]=shell_ft(ks,d.r,d.sig)
    diag[:,-1]=(d.rate**2/(d.rate**2+ks**2))**2
    diag*= (1+(ks/5)**2)[:,None]
    L=np.vstack([L,-diag]);b=np.r_[b,np.zeros(len(ks))]
    base=csr_matrix(L)
    conditioning=1/np.maximum(1,M.max(axis=0)/20)
    cuts=[]
    # Store separating eigenvectors with exact annulus edges and physical amplitudes.
    saved=[]
    for it in range(opt.rounds):
        lhs=vstack([base,csr_matrix(-np.array(cuts))],format='csr') if cuts else base
        sol=linprog(-d.E*conditioning,A_ub=lhs.multiply(conditioning),b_ub=np.r_[b,np.zeros(len(cuts))],bounds=(0,None),
                    method='highs-ipm',options={'threads':1,'primal_feasibility_tolerance':1e-8,
                    'dual_feasibility_tolerance':1e-8})
        if not sol.success:raise RuntimeError(sol.message)
        x=sol.x*conditioning
        vals=M@x
        bad=np.flatnonzero(vals>1.000001)
        if len(bad):
            idx=bad[np.argsort(vals[bad])[-7:]]
            base=vstack([base,csr_matrix(M[idx])],format='csr')
            b=np.r_[b,np.ones(len(idx))]
        minimum=0.;new=[]
        for number,o in enumerate(oracles):
            ev,V=eigh(o.matrix(x))
            minimum=min(minimum,ev[0])
            pick=np.flatnonzero(ev < -2e-6)[:10]
            if len(pick):
                rows=o.cuts(V[:,pick])
                new.extend(rows)
                saved.extend((it,number,float(e),v) for e,v in zip(ev[pick],o.profiles(V[:,pick])))
        if it%5==0 or it==opt.rounds-1 or not new:
            print(it,'E',-sol.fun,'min',minimum,'maxM',max(vals),'cuts',len(cuts),flush=True)
        if len(cuts)>200 and it%4==3:
            sl=sol.ineqlin.residual[-len(cuts):]
            cuts=[c for c,keep in zip(cuts,sl<8e-5) if keep]
        cuts.extend(new)
        if it%5==0 or it==opt.rounds-1 or not new:
            np.savez_compressed(HERE/(opt.tag+'.npz'),x=x,h=d.h,nb=d.nb,radial=opt.radial,cubic=opt.cubic,
                         E=d.E@x,A=d.A@x,M=max(vals),min_eig=minimum,iteration=it,
                         r=d.r,sigma=d.sig,logtheta_nodes=np.arange(d.nb+1)*d.h)
            for no,o in enumerate(oracles):
                idx=[t for t in saved if t[1]==no]
                np.savez_compressed(HERE/(opt.tag+'_cuts'+str(no)+'.npz'),
                     edges=o.edges,iteration=[t[0] for t in idx],value=[t[2] for t in idx],
                     psi=np.array([t[3] for t in idx]))
        if not new and not len(bad): break


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--h',type=float,default=.12)
    p.add_argument('--nb',type=int,default=19)
    p.add_argument('--radial',type=int,default=39)
    p.add_argument('--rounds',type=int,default=65)
    p.add_argument('--cubic',action='store_true')
    p.add_argument('--tag',default='smooth_fit')
    optimize(p.parse_args())
