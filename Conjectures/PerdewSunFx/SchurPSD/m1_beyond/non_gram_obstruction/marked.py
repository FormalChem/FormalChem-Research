"""Reweight individual ordered marked correlations in groups; coefficients need not factor."""
import argparse
import json
import numpy as np
from scipy.special import erf,roots_hermitenorm,roots_legendre,spherical_jn
from scipy.linalg import cho_factor,cho_solve
from primal import Dictionary,HERE,shell_ft
from barrier import fit,Fiber


def ball_cross(x,a,b):
    """Odd polynomial x*volume(B_a intersect (x+B_b))."""
    r=np.abs(x); t=a+b; s=abs(a-b)
    return np.sign(x)*np.where(r<s,4*np.pi/3*min(a,b)**3*r,
                   np.where(r<t,np.pi/12*(t-r)**2*(r*r+2*r*t-3*s*s),0))


def cross(z,u,v):
    return ball_cross(z,u[1],v[1])-ball_cross(z,u[0],v[1])-ball_cross(z,u[1],v[0])+ball_cross(z,u[0],v[0])


def smooth(r,u,v,sig,gh):
    z,w=gh
    Y=cross(r[:,None]+sig*z,u,v)
    pos=r!=0
    p=np.zeros(len(r));p[pos]=(Y[pos]@w)/r[pos]
    p[~pos]=Y[~pos]@(w*z/sig)
    return p


def energy(u,v,sig):
    a,b=u;c,d=v
    nodes=np.unique(np.r_[0,[x+y for x in u for y in v], [abs(x-y) for x in u for y in v],
                          min(b+d,sig*5),min(b+d,sig*12)])
    lo=nodes[:-1,None];hi=nodes[1:,None]
    z=(lo+hi)/2+(hi-lo)/2*GL[0]
    return float(4*np.pi*((hi-lo)/2*cross(z,u,v)*erf(z/(2**.5*sig))) .sum(axis=0)@GL[1])


GL=roots_legendre(16)


def vf(q,a,b):
    def V(r): return (4*np.pi*r**3/3)*np.where(q*r<1e-5,1.,3*spherical_jn(1,q*r)/np.maximum(q*r,1e-20))
    return V(b)-V(a)


class Marked:
    def __init__(self,ratio,n,groups,s,dr,free,a):
        self.ratio,self.marks,self.a=ratio,n,a
        self.theta=ratio**np.arange(n)
        self.free=free
        self.sref=s
        self.sigma=np.full(free,.075);self.radii=np.arange(free)*dr
        source=json.loads((HERE.parent/'obstruction_proof/obstruction_witness.json').read_text())
        old=np.array(source['mark_numerators'])/source['mark_denominator']
        outer=source['outer_radius_numerator']/source['outer_radius_denominator']
        rold=(np.arange(len(old))+.5)/len(old)*outer
        edges=old[0]*ratio**(np.arange(n-1)+.5)
        redge=np.interp(edges,old[::-1],rold[::-1])
        self.rb=np.r_[0,redge,outer]
        marks=old[0]*self.theta
        volume=np.diff(self.rb**3)*4*np.pi/3
        mass=marks**3*volume
        # Make the piecewise-constant density carry unit mass.
        marks/=mass.sum()**(1/3)
        self.m=marks
        self.volume=volume
        mass=marks**3*volume
        self.SI=mass@(marks)
        self.pack=[];self.ids=[]
        k=0
        for j in range(n):
            idx=np.arange(n-j)
            sets=np.array_split(idx,min(groups,len(idx))) if not groups==0 else [np.array([i]) for i in idx]
            self.pack.append(sets)
            self.ids.append(np.arange(k,k+len(sets)+free));k+=len(sets)+free
        self.n=k+1
        self.ids[0]=np.r_[self.ids[0],k]
        self.A=np.zeros(self.n);self.E=np.zeros(self.n)
        for j,sets in enumerate(self.pack):
            th=self.theta[j]
            for col,sel in zip(self.ids[j],sets):
                h=.5 if j==0 else 1.
                for i in sel:
                    v=i+j;ai,aj=marks[[i,v]]
                    coeff=h*ai**3*aj**3/self.SI
                    sig=s*np.sqrt(ai**-2+aj**-2)
                    e=energy(self.rb[i:i+2],self.rb[v:v+2],sig)
                    self.E[col]+=coeff*e
                    self.A[col]+=h*(ai+aj)*mass[i]*mass[v]/self.SI
            ids=self.ids[j][len(sets):len(sets)+free]
            if free:
                self.A[ids]=th**3*(1+th)
                self.E[ids]=th**3*np.divide(erf(self.radii/(2**.5*self.sigma)),self.radii,
                                     out=(2/np.pi)**.5/self.sigma,where=self.radii!=0)
        self.A[-1]=2;self.E[-1]=a/2
        self.scale=1/self.A
        self.R=np.array([]);self.s=np.array([])
        self.gh=roots_hermitenorm(20);self.gh=(self.gh[0],self.gh[1]/np.sqrt(2*np.pi))

    def M(self,r):
        from primal import shell_value
        M=np.zeros((len(r),self.n));a=self.m
        for j,sets in enumerate(self.pack):
            th=self.theta[j]
            for col,sel in zip(self.ids[j],sets):
                for i in sel:
                    v=i+j;ai,aj=a[[i,v]]
                    u,w=self.rb[i:i+2],self.rb[v:v+2]
                    sig=self.sref*(ai**-2+aj**-2)**.5
                    h=.5 if j==0 else 1.
                    p=smooth(r/ai,u,w,sig,self.gh)
                    p2=p if i==v else smooth(r/aj,u,w,sig,self.gh)
                    M[:,col]+=h*(ai**4*p+aj**4*p2)/self.SI
            if self.free:
                ids=self.ids[j][len(sets):len(sets)+self.free]
                M[:,ids]=shell_value(r,self.radii,self.sigma)+th**4*shell_value(r/th,self.radii,self.sigma)
        M[:,-1]=self.a**3/(4*np.pi)*np.exp(-self.a*r)
        return M

    def blocks(self,k):
        out=[]
        for j,sets in enumerate(self.pack):
            z=k[:len(k)-j]
            th=self.theta[j]
            B=np.zeros((len(z),len(self.ids[j])))
            for col,sel in enumerate(sets):
                for i in sel:
                    ai=self.m[i];iv=i+j
                    # phat = h ai^4/aj^3 fhat_i(ai k) fhat_j(ai k)
                    q=ai*z;rb=self.rb
                    B[:,col]+=(.5 if j==0 else 1)*ai**7/self.SI*vf(q,*rb[i:i+2])*vf(q,*rb[iv:iv+2])
            B[:,:len(sets)]*=np.exp(-.5*(self.sref*z)**2*(1+th**-2))[:,None]
            if self.free:
                B[:,len(sets):len(sets)+self.free]=shell_ft(z,self.radii,self.sigma)
            if j==0: B[:,-1]=(self.a**2/(z*z+self.a**2))**2
            out.append(B)
        return out

    def constant(self,omegas):
        arr=np.zeros((len(omegas),self.n))
        for j,(t,ids) in enumerate(zip(self.theta,self.ids)):
            arr[:,ids]=2*(t**.5/(1+t))*np.cos(j*omegas)[:,None]*self.A[ids]
        return arr


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for k,v in dict(ratio=.90,marks=25,groups=3,s=.007,dr=.14,free=0,a=10.,phases=2,
                    low=-55,tau=3e-9,name='marked_search').items():
        ap.add_argument('--'+k,type=type(v),default=v)
    q=ap.parse_args()
    d=Marked(q.ratio,q.marks,q.groups,q.s,q.dr,q.free,q.a)
    gram=np.zeros(d.n)
    for ids,sets in zip(d.ids,d.pack): gram[ids[:len(sets)]]=1
    print('reference E,A,M',d.E@gram,d.A@gram,max(d.M(np.linspace(0,2,91))@gram),flush=True)
    fit(d,q.phases,q.name,q.low,q.tau)
    import json
    (HERE/(q.name+'.json')).write_text(json.dumps(vars(q),indent=2)+'\n')
