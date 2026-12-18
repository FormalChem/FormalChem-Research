"""Finite basis PQG. Eliminate the particle trace, conserve Sz and reflection parity."""
from itertools import combinations
from math import comb
import numpy as np
from scipy.linalg import cho_factor, cho_solve, solve_triangular
from orbitals import spin_integrals


class PQG:
    def __init__(self, ell, n):
        self.n = n
        self.m = m = 2*len(ell)
        self.pairs = pairs = list(combinations(range(m),2))
        self.trace = t = comb(n,2)
        pair_index = {p:i for i,p in enumerate(pairs)}
        def sector(pair, particle_hole=False):
            a,b=pair
            spin=(a%2-b%2) if particle_hole else (a%2+b%2)
            return spin,(ell[a//2]+ell[b//2])%2
        group = [sector(p) for p in pairs]
        self.coordinates = [(i,j) for i in range(len(pairs)) for j in range(i+1)
                            if group[i]==group[j] and (i,j)!=(len(pairs)-1,)*2]
        dim = len(self.coordinates)+1
        dp = np.zeros((len(pairs),len(pairs),dim))
        for i in range(len(pairs)):
            dp[i,i,0] = t/len(pairs)
        for col,(i,j) in enumerate(self.coordinates,1):
            dp[i,j,col]=dp[j,i,col]=1
            if i==j:
                dp[-1,-1,col]=-1
        self.dp = dp
        zero = np.zeros(dim)
        identity = zero.copy()
        identity[0]=1
        def d(a,b,c,e):
            if a==b or c==e:
                return zero
            i=pair_index[min(a,b),max(a,b)]
            j=pair_index[min(c,e),max(c,e)]
            return dp[i,j] if ((a<b)==(c<e)) else -dp[i,j]
        self.gamma = g = np.array([[sum((d(a,b,c,b) for b in range(m)),start=zero)/(n-1)
                                   for c in range(m)] for a in range(m)])
        self.blocks=[]
        for name,items in [('P',pairs), ('Q',pairs), ('G',[(a,b) for a in range(m) for b in range(m)])]:
            labels=[sector(p,name=='G') for p in items]
            for label in sorted(set(labels)):
                select=[p for p,l in zip(items,labels) if l==label]
                def entry(i,j):
                    a,b=i; c,e=j
                    if name=='P':
                        return d(a,b,c,e)
                    if name=='Q':
                        return (d(a,b,c,e)+(int(a==c and b==e)-int(a==e and b==c))*identity
                                -(a==c)*g[b,e]-(b==e)*g[a,c]+(a==e)*g[b,c]+(b==c)*g[a,e])
                    return (b==e)*g[a,c]-d(a,e,c,b)
                b=np.array([[entry(i,j) for j in select] for i in select])
                self.blocks.append((b[:,:,0].copy(),b[:,:,1:].copy()))

    def solve(self,h,eri,tolerance=2e-7):
        hs,v,_=spin_integrals(h,eri)
        obj = np.einsum('ij,ijk->k',hs,self.gamma) + np.einsum('ij,ijk->k',v,self.dp)
        c = obj[1:]
        x=np.zeros_like(c)
        def evaluate(x,mu,derivatives):
            val=obj[0]+c@x
            grad=c.copy()
            curvature=np.zeros((len(c),len(c)))
            for base,jac in self.blocks:
                b=base+jac@x
                try:
                    l=np.linalg.cholesky(b)
                except np.linalg.LinAlgError:
                    return np.inf,None,None
                val-=2*mu*sum(np.log(l.diagonal()))
                if derivatives:
                    size=len(l)
                    inv=solve_triangular(l,np.eye(size),lower=True,check_finite=False)
                    a=(inv@jac.reshape(size,-1)).reshape(jac.shape)
                    a=np.einsum('ija,kj->ika',a,inv,optimize=True)
                    grad-=mu*np.einsum('iia->a',a)
                    flat=a.reshape(size*size,-1)
                    curvature+=mu*(flat.T@flat)
            return val,grad,curvature
        ans = {}
        rank_sum=sum(len(b) for b,_ in self.blocks)
        for mu in 0.2*0.2**np.arange(17):
            for step in range(60):
                val,grad,curv=evaluate(x,mu,True)
                try:
                    direction=cho_solve(cho_factor(curv,check_finite=False),-grad,check_finite=False)
                except np.linalg.LinAlgError:
                    direction=-np.linalg.lstsq(curv,grad,rcond=1e-15)[0]
                decrement=-grad@direction
                if decrement < 1e-20:
                    break
                scale=1.
                while scale>2**-38:
                    trial=x+scale*direction
                    tval,_,_=evaluate(trial,mu,False)
                    if tval <= val-0.01*scale*decrement+5e-15:
                        x=trial
                        break
                    scale/=2
                else:
                    break
            _,grad,_=evaluate(x,mu,True)
            primal=float(obj[0]+c@x)
            defect=np.zeros(self.dp.shape[:2])
            for z,(i,j) in zip(grad,self.coordinates):
                if i==j:
                    defect[i,j]=z
                else:
                    defect[i,j]=defect[j,i]=z/2
            density=self.dp[:,:,0]+self.dp[:,:,1:]@x
            lower=primal-mu*rank_sum+self.trace*np.linalg.eigvalsh(defect)[0]-np.sum(defect*density)
            if not ans or lower>ans['dual_lower_float']:
                ans['dual_lower_float']=float(lower)
                self.certificate_point=(float(mu),x.copy())
            ans['primal_upper_float']=min(ans.get('primal_upper_float',np.inf),primal)
            if ans['primal_upper_float']-ans['dual_lower_float']<tolerance or mu<1e-9:
                break
        ans['duality_gap_float']=ans['primal_upper_float']-ans['dual_lower_float']
        return ans
