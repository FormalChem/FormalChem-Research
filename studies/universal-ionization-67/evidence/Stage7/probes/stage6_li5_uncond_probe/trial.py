"""Li- STO pair CI. Floating-point orbital/CI search only. Run exact.py for rational replay."""
from functools import cache
from math import factorial as fac, comb
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import minimize
from scipy.linalg import eigh
from itertools import product

@cache
def gaunt(a,b,l):
    # integral P_a P_b P_l dt/2 via coefficients in the Legendre recurrence
    row={b:Q(1)}
    prev={}
    for m in range(a):
        nxt={}
        for i,val in row.items():
            c=val*Q(2*m+1,(m+1)*(2*i+1))
            nxt[i+1]=nxt.get(i+1,0)+c*(i+1)
            if i: nxt[i-1]=nxt.get(i-1,0)+c*i
        for i,val in prev.items(): nxt[i]=nxt.get(i,0)-val*Q(m,m+1)
        prev,row=row,nxt
    return row.get(l,Q(0))/(2*l+1)

def radial(basis,exact=False):
    """(power n in r^n exp(-zr), z). measure r^2 dr, angular probability measure."""
    dtype=object if exact else float
    sn=[];hn=[]
    for a,group in enumerate(basis):
        s=np.zeros((len(group),)*2,dtype=dtype)
        h=s.copy()
        for i,(n,x) in enumerate(group):
            for j,(m,y) in enumerate(group):
                def moment(k):return fac(n+m+k)/(x+y)**(n+m+k+1)
                s[i,j]=moment(2)
                h[i,j]=((n*m+a*(a+1))*moment(0)-(n*y+m*x+6)*moment(1)+x*y*s[i,j])/2
        sn.append(s);hn.append(h)
    pairs={}
    for a,group in enumerate(basis):
        for b,other in enumerate(basis):
            if b<a:continue
            for l in range(abs(a-b),a+b+1,2):
                powers,exps=zip(*[(n+m+2,x+y) for (n,x),(m,y) in product(group,other)])
                pairs.setdefault(l,{})[a,b]=(powers,exps)
    rs={}
    for l,groups in pairs.items():
        for (a,b),(p,x) in groups.items():
            for (c,d),(q,y) in groups.items():
                if (a,b)>(c,d):continue
                # Only aa|bb at L=0 and ab|ab for each admissible L are needed.
                if (a,b)!=(c,d) and l:continue
                n1,n2,n3,n4=map(lambda i:len(basis[i]),(a,b,c,d))
                def triangle(p,x,q,y):
                    e=np.array(p)-l-1
                    t=np.array(p)[:,None]+np.array(q)
                    X=np.array(x,dtype=dtype)
                    Y=X[:,None]+np.array(y,dtype=dtype)
                    fact=np.array([fac(i) for i in range(t.max()+1)],dtype=dtype)
                    out=0
                    for j in range(e.max()+1):
                        coef=np.array([comb(int(i),j)*fac(j) for i in e],dtype=dtype)
                        out=out+(coef/X**(j+1))[:,None]*fact[t-j-1]/Y**(t-j)
                    return out
                R=(triangle(p,x,q,y)+triangle(q,y,p,x).T).reshape(n1,n2,n3,n4)
                rs[a,b,c,d,l]=R
    return sn,hn,rs

def orthogonal(basis):
    s,h,rs=radial(basis)
    A=[np.linalg.inv(np.linalg.cholesky(u)) for u in s]
    # Rotate s orbitals to RHF for a well-conditioned starting point
    x=A[0]
    for k in range(40):
        p=x[:2].T@x[:2]
        F=h[0]+np.einsum('ijkl,kl->ij',rs[0,0,0,0,0]*2-rs[0,0,0,0,0].swapaxes(1,2),p)
        x=eigh(F,s[0])[1].T
    A[0]=x
    h=[t@b@t.T for t,b in zip(A,h)]
    for (a,b,c,d,l),R in rs.items():
        rs[a,b,c,d,l]=np.einsum('ijkl,pi,qj,rk,sl->pqrs',R,A[a],A[b],A[c],A[d],optimize=True)
    return A,h,rs

class CI:
    """Ordered (l,i,j) spin singlet pair, angular factor sqrt(2l+1) P_l.
    T[(a,i,j),(b,k,l)] symmetric in i,j and k,l and under pair exchange.
    Spin block up,down,up,down: (1 - swap(1,3)) T, indices zero-based.
    """
    def __init__(self,basis):
        self.basis=basis
        A,h,rs=orthogonal(basis)
        self.A=A
        self.dims=dims=list(map(len,basis))
        self.size=M=sum(n*n for n in dims)
        self.off=off=np.cumsum([0]+[n*n for n in dims])
        self.blocks=[slice(i,j) for i,j in zip(off,off[1:])]
        self.one=np.zeros((M,M));self.V=np.zeros((M,M))
        self.jk=[]
        self.swap=np.concatenate([i+np.arange(n*n).reshape(n,n).T.ravel() for i,n in zip(off,dims)])
        for a,n in enumerate(dims):
            i=self.blocks[a]
            self.one[i,i]=np.kron(h[a],np.eye(n))+np.kron(np.eye(n),h[a])
            for b,m in enumerate(dims):
                j=self.blocks[b]
                if a>b: continue
                R=sum(float(gaunt(a,b,l))*rs[a,b,a,b,l] for l in range(b-a,a+b+1,2))
                B=R.transpose(0,2,1,3).reshape(n*n,m*m)*np.sqrt((2*a+1)*(2*b+1))
                self.V[i,j]=B;self.V[j,i]=B.T
                JK=4*rs[a,a,b,b,0].transpose(0,2,1,3)-2*R.transpose(0,3,2,1)
                self.jk.append((i,j,n,m,JK.reshape(n*m,n*m)))
    def flip(self,T):
        # Projection of a crossed matching onto two scalar pairs.
        Y=np.zeros_like(T)
        for a,(i,n) in enumerate(zip(self.blocks,self.dims)):
            Y[i,i]=T[i,i].reshape((n,)*4).swapaxes(1,3).reshape(n*n,n*n)/(2*a+1)
        return Y
    def sym(self,T):
        v=self.swap
        T=(T+T.T)/2
        T=(T+T[v])/2
        return (T+T[:,v])/2
    def act(self,T):
        # Contract spectators first. Four exchange matrix elements at edges of
        # the crossed four-cycle and two at its diagonals.
        X=self.flip(T)
        L=self.one@T
        W=self.V@T
        Y=2*L-self.one@X-self.flip(L)
        Y+=2*(W-self.V@X-self.flip(W))
        for i,j,n,m,JK in self.jk:
            D=T[i,j].reshape(n,n,m,m).transpose(0,2,1,3).reshape(n*m,n*m)
            B=(JK@D).reshape(n,m,n,m).transpose(0,2,1,3).reshape(n*n,m*m)
            Y[i,j]+=B
            if i!=j: Y[j,i]+=B.T
        return self.sym(Y),self.sym(T-X)
    def energy(self,T):
        H,S=self.act(T)
        return np.sum(T*H)/np.sum(T*S)
    def optimize(self,rank=1,init=None,limit=240):
        n=self.size
        p=np.arange(n);v=p<=self.swap
        idx=p[v]
        m=len(idx)
        def unpack(x):
            out=np.zeros((2*rank,n))
            out[:,idx]=out[:,self.swap[idx]]=x.reshape(2*rank,m)
            return out[:rank],out[rank:]
        def fun(x):
            C,D=unpack(x)
            T=C.T@D;T=T+T.T
            H,S=self.act(T)
            norm=(S*T).sum()
            e=(H*T).sum()/norm
            y=(H-e*S)*(4/norm)
            g=np.vstack((D@y,C@y))
            g[:,idx]+=g[:,self.swap[idx]]*(idx!=self.swap[idx])
            return e,g[:,idx].ravel()
        c=np.zeros((rank,n));d=c.copy()
        c[0,0]=d[0,self.dims[0]+1]=1
        for i in range(1,rank):
            c[i,i]=c[i,self.swap[i]]=.1
        if init is not None:
            for u,w in zip([c,d],init):u[:len(w)]=w
        start=np.vstack((c,d))[:,idx].ravel()
        r=minimize(fun,start,jac=True,method="BFGS",options=dict(gtol=5e-8,maxiter=limit))
        return r.fun,unpack(r.x),r.nit

def basis(zs):
    return [[(a,float(z)) if not isinstance(z,tuple) else z for z in g] for a,g in enumerate(zs)]

small=[ [2.7,(1,.45),(1,.9)], [.52,3.4] ]
medium=[[2.7,4.4,(1,.45),(1,.9)],[.4,.95,3.5],[.9,4.3]]
large=[[2.7,4.6,8,1.5,.9,.48,.25],[.32,.55,1,2.1,3.6,6.5],[.6,1.1,2.9,5.4],[1,3.5,6]]
big=[[2.7,4.2,7,13,1.65,1,.65,.39,.22],[.26,.45,.75,1.3,2.3,3.7,6.2,11],[.45,.8,1.4,2.6,4.2,7.5],[.75,1.6,3.4,5.5,10],[1,3,5,9]]
if __name__=='__main__':
    for z in [small,medium,large[:3],large,big[:3],big[:4],big]:
        t=CI(basis(z))
        init=None
        for rank in (1,2):
            e,init,k=t.optimize(rank,init)
            print(t.dims,rank,e,k,flush=True)
