"""Log-determinant barrier for the finite PSD restrictions of the positive-shell LP."""
import argparse
import numpy as np
from scipy.linalg import cho_factor,cho_solve
from primal import Dictionary,HERE,shell_ft


class Fiber:
    def __init__(self, d, phase, low=-50):
        th=d.theta
        cut=9/np.min(d.s) if not hasattr(d,'blocks') else 9/d.sref
        self.k=d.ratio**(-np.arange(low,int(np.ceil(np.log(cut)/-np.log(d.ratio)))+1)-phase)
        k=self.k
        w=1+(k/8)**2
        if hasattr(d,'blocks'):
            blocks=d.blocks(k)
            self.ids=d.ids
            self.B=[]
            for j,(t,B,ids) in enumerate(zip(th,blocks,d.ids)):
                nn=len(k)-j
                self.B.append((1+(j==0))*t**3.5*(w[:nn]*w[j:])[:,None]*B*d.scale[ids])
            return
        ft=shell_ft(k,d.R,d.s)
        self.ids=[]; self.B=[]
        # Fold the stabilizer into the diagonal block.
        for j,t in enumerate(th):
            i=np.arange(len(k)-j)
            block=t**3.5*(w[i]*w[i+j])[:,None]*ft[i]
            ids=np.arange(j*d.nr,(j+1)*d.nr)
            if j==0:
                block=2*np.column_stack([block,w*w*(d.a**2/(k*k+d.a**2))**2])
                ids=np.r_[ids,d.n-1]
            self.ids.append(ids)
            self.B.append(block*d.scale[ids])

    def mat(self,x):
        K=np.zeros((len(self.k),len(self.k)))
        for j,(B,ix) in enumerate(zip(self.B,self.ids)):
            i=np.arange(len(K)-j)
            K[i,i+j]=B@x[ix]
            if j: K[i+j,i]=K[i,i+j]
        return K

    def add(self,x,g,H):
        K=self.mat(x)
        fact,lo=cho_factor(K,lower=True,check_finite=False)
        val=-2*np.log(fact.diagonal()).sum()
        if g is None: return val
        Z=cho_solve((fact,lo),np.eye(len(K)),check_finite=False)
        n=len(K)
        for i,(I,B) in enumerate(zip(self.ids,self.B)):
            g[I]-=(1+(i>0))*Z.diagonal(i)@B
            for j in range(i+1):
                J,C=self.ids[j],self.B[j]
                a,b=n-i,n-j
                ker=Z[:a,:b]*Z[i:,j:]
                if j: ker+=Z[:a,j:]*Z[i:,:b]
                if i and not j: ker*=2
                if i and j: ker*=2
                G=B.T@(ker@C)
                H[np.ix_(I,J)]+=G
                if i!=j: H[np.ix_(J,I)]+=G.T
        return val


def fit(d,phases,name,low,tau_min,warm=None):
    r=np.arange(0,2.65,.009)
    M=d.M(r)
    symbol=d.constant(np.linspace(0,np.pi,240))
    L=np.vstack([d.A,M,-symbol])*d.scale
    b=np.r_[np.ones(len(r)+1),np.zeros(len(symbol))]
    fibers=[Fiber(d,p,low) for p in np.arange(phases)/phases]
    c=-d.E*d.scale
    x=np.full(d.n,1e-11)
    x[-1]=min(.002,1/d.a**3)
    if hasattr(d,'pack'):
        for ids,sets in zip(d.ids,d.pack):
            x[ids[:len(sets)]]+=.8/d.scale[ids[:len(sets)]]
    if warm:
        z=np.load(HERE/(warm+'.npz'))
        old=z['x']/d.scale
        # Mixing in a diagonal gives a strictly feasible restart.
        for a in [1e-6,1e-5,1e-4,.001,.005,.02,.1,.4]:
            y=old*(1-a)+x*a+x*1e-8
            if min(b-L@y)>0 and min(np.linalg.eigvalsh(f.mat(y))[0] for f in fibers)>0:
                x=y;break

    def barrier(x,derivs):
        sl=b-L@x
        if np.min(x)<=0 or np.min(sl)<=0:
            raise ValueError
        v=-np.sum(np.log(x))-np.sum(np.log(sl))
        g=H=None
        if derivs:
            U=L/sl[:,None]
            g=-1/x+U.sum(axis=0)
            H=np.diag(x**-2)+U.T@U
        for fiber in fibers:
            v+=fiber.add(x,g,H)
        return v,g,H

    tau_start=2e-5 if hasattr(d,'pack') else .002
    for tau in np.geomspace(tau_start,tau_min,int(np.ceil(np.log(tau_start/tau_min)/np.log(4)))+1):
        for it in range(110):
            v,g,H=barrier(x,True)
            g+=c/tau
            D=1/np.sqrt(np.diag(H))
            h=(H*D[:,None])*D
            try: fact=cho_factor(h,lower=True,check_finite=False)
            except np.linalg.LinAlgError: fact=cho_factor(h+1e-12*np.eye(len(h)),lower=True)
            dx=-D*cho_solve(fact,D*g,check_finite=False)
            slope=g@dx
            if -slope < .02: break
            step=1.
            for bt in range(65):
                try:
                    y=x+step*dx
                    new=barrier(y,False)[0]
                    if (new-v)+step*(c@dx)/tau <= .01*step*slope:
                        x=y; break
                except (ValueError,np.linalg.LinAlgError): pass
                step*=.5
            else: break
        print('tau',tau,it,'E',-c@x,'stabilizer',x[-1],flush=True)
        np.savez(HERE/(name+'.npz'),x=x*d.scale,E=-c@x,A=d.A@(x*d.scale),ratio=d.ratio,
                 marks=d.marks,R=d.R,s=d.s,a=d.a,phase_count=phases,low=low,tau=tau)
    return x


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--ratio',type=float,default=.84);p.add_argument('--marks',type=int,default=11)
    p.add_argument('--dr',type=float,default=.10);p.add_argument('--sigma',type=float,nargs='+',default=[.08])
    p.add_argument('--a',type=float,default=8.);p.add_argument('--phases',type=int,default=2)
    p.add_argument('--low',type=int,default=-35);p.add_argument('--tau',type=float,default=1e-9)
    p.add_argument('--name',default='interior');p.add_argument('--warm')
    a=p.parse_args(); d=Dictionary(a.ratio,a.marks,a.dr,a.sigma,a.a)
    fit(d,a.phases,a.name,a.low,a.tau,a.warm)
