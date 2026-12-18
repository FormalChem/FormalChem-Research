from smooth import *
from numpy.polynomial.legendre import legvander
from math import factorial
def angle_grid(f,N,n,h,L,J,pri,win=True):
    a,b,d,w,z,m=pairs(f,N,n,h)
    s=gl(n)[0][:,None]
    r=s*gl(n)[0]
    c=(r*r+s*s).ravel()[:,None]-d*d
    c=np.clip(c/(2*r*s).ravel()[:,None],-1,1)
    # P_l(x.y) is PSD for each l, all angular m included
    P=legvander(c,L)
    a0=profile(f,N,np.zeros(1))[0]
    A=legvander((2*a/a0-1).ravel(),J-1)*np.sqrt(a)
    B=legvander((2*b/a0-1).ravel(),J-1)*np.sqrt(b)
    M=np.einsum('ij,ik->ijk',A,B).reshape(len(a),J*J)
    C=(a[:,:,None]*bern(a/a0,pri)+b[:,:,None]*bern(b/a0,pri))[:,0,:]
    budget=(m*z)@bern(z/a0,pri)
    U=[];shell=[];cost=[];des=[]
    if win:
        for k in [0,1,2,3,5,8]:
            if k>L: continue
            H=np.array([(2*l+1)*(factorial(k)**2/(factorial(k-l)*factorial(k+l+1)))**2 for l in range(k+1)])
            D=P[:,:,:k+1]@H
            for power in [0,1,2,4]:
                for reverse in [False,True] if power else [False]:
                    radial=lambda x: (1-x/a0 if reverse else x/a0)**power
                    mass=(m@radial(z))*(nodes(f,N,n)[1]@nodes(f,N,n)[2])/(k+1)
                    if mass<1.0001 or mass>N-.0001: continue
                    U.append((2*D*radial(a)*radial(b)).ravel())
                    cost.append(gates.capacity(mass))
                    des.append([k,power,reverse,mass])
    return d,w,2*P,M,C,budget,np.array(U).reshape(-1,d.size),np.array(cost)/(nodes(f,N,n)[1]@nodes(f,N,n)[2]),des
def train_ang(f,N,n,h,L,J,pri=5,rank=4,it=600,win=False,seed=323):
    d,w,P,M,C,bd,U,price,ds=angle_grid(f,N,n,h,L,J,pri,win)
    m=pri+1; k=m+len(U)
    def loss(x):
        H=x[k:].reshape(L+1,J,rank)
        X=(H@H.transpose(0,2,1)).reshape(L+1,-1)
        F=np.einsum('ikl,il->ik',P,M@X.T)
        R=1+d*(F-(C@x[:m])[:,None]-(x[m:k]@U).reshape(d.shape))
        t=w*(R>0)
        val=t.ravel()@R.ravel()+bd@x[:m]+price@x[m:k]
        v=t*d
        G=(np.einsum('ik,ikl->li',v,P)@M).reshape(L+1,J,J)
        return val,np.r_[bd-C.T@v.sum(1),price-U@v.ravel(),((G+G.transpose(0,2,1))@H).ravel()]
    rng=np.random.default_rng(seed)
    x0=np.r_[np.ones(m)*.72,np.zeros(k-m),.08*rng.standard_normal((L+1)*J*rank)]
    sol=minimize(loss,x0,jac=True,bounds=[(0,None)]*k+[(None,None)]*(len(x0)-k),method='L-BFGS-B',
        options=dict(maxiter=it,maxls=45,ftol=1.e-13,gtol=1.e-9,maxcor=25))
    x=sol.x
    return dict(case=f,N=N,n=n,h=h,L=L,J=J,pri=pri,rank=rank,iterations=int(sol.nit),status=sol.message,raw=sol.fun,
        mu=x[:m].tolist(),QG=x[m:k].tolist(),windows=ds,win=win,H=x[k:].reshape(L+1,J,rank).tolist())
def replay_ang(rec,n,h):
    f,N,L,J,pri,win=(rec[k] for k in ('case','N','L','J','pri','win'))
    d,w,P,M,C,bd,U,price,ds=angle_grid(f,N,n,h,L,J,pri,win)
    H=np.array(rec['H']); mu=np.array(rec['mu']);qg=np.array(rec['QG'])
    X=(H@H.transpose(0,2,1)).reshape(L+1,-1)
    F=np.einsum('ikl,il->ik',P,M@X.T)
    R=1+d*(F-(C@mu)[:,None]-(qg@U).reshape(d.shape))
    return (w*np.maximum(R,0)).sum()+bd@mu+price@qg
if __name__=='__main__':
    for f,N in CASES:
        rec=train_ang(f,N,22,38,14,7,it=700)
        print(f,N,rec['raw'],replay_ang(rec,50,82),flush=True)
