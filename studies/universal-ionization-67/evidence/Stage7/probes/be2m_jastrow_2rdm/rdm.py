"""Fixed-N two-RDM relaxations. CAR maps and certificate arithmetic use integers."""
import base64
import json
import zlib
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, sqrt
from pathlib import Path
from time import monotonic

import clarabel
import numpy as np
from scipy import sparse

ROOT=Path(__file__).resolve().parent
LEVELS=('PQG','PQGT1','PQGT1T2')
GRAM=10**10
POINT=10**12


def adj(w):
    return tuple(-a for a in reversed(w))


@lru_cache(maxsize=150000)
def normal(w):
    # Creations ascending, then annihilations descending.
    for i,(a,b) in enumerate(zip(w,w[1:])):
        if a==b:
            return {}
        if (a<0<b) or ((a>0)==(b>0) and a>b):
            # For negatives ascending also places the largest orbital first.
            out=Counter({k:-v for k,v in normal(w[:i]+(b,a)+w[i+2:]).items()})
            if a==-b:
                out.update(normal(w[:i]+w[i+2:]))
            return {k:v for k,v in out.items() if v}
    return {w:1}


def make_sparse(rows,d):
    rr=[]; cc=[]; data=[]
    for row,terms in enumerate(rows):
        for j,v in terms.items():
            if v:
                rr.append(row); cc.append(j); data.append(v)
    return sparse.csr_matrix((data,(rr,cc)),shape=(len(rows),d),dtype=np.int64)


class Model:
    def __init__(self,m,ell,mag,n):
        self.m,self.n=m,n
        self.pairs=list(combinations(range(1,m+1),2))
        self.one=[(i,) for i in range(1,m+1)]
        def charge(word):
            spin=ml=parity=0
            for a in word:
                i=abs(a)-1
                s=1 if a>0 else -1
                spin+=s*(2*(i%2)-1); ml+=s*mag[i//2]; parity+=ell[i//2]
            return spin,ml,parity%2
        self.keys={():0}
        self.coords=[]
        for items in (self.one,self.pairs):
            for i,a in enumerate(items):
                for j,b in enumerate(items[:i+1]):
                    if charge(a)!=charge(b):
                        continue
                    idx=len(self.coords)+1
                    self.keys[a+adj(b)]=self.keys[b+adj(a)]=idx
                    self.coords.append((a,b))
        self.d=len(self.coords)+1
        def expression(poly):
            out=Counter()
            for word,c in poly.items():
                if not c:
                    continue
                assert len(word)<=4
                if word in self.keys:
                    out[self.keys[word]]+=c
            return out
        trace=Counter({0:-comb(n,2)})
        trace.update(self.keys[p+adj(p)] for p in self.pairs)
        eq=[trace]
        for a,b in self.coords:
            if len(a)==2:
                break
            poly=Counter({a+adj(b):-(n-1)})
            for k in range(1,m+1):
                poly.update(normal(a+(k,-k)+adj(b)))
            eq.append(expression(poly))
        self.eq=make_sparse(eq,self.d)
        ids=list(range(1,m+1))
        words={'P':[adj(p) for p in self.pairs], 'Q':self.pairs,
               'G':[(a,-b) for a,b in product(ids,repeat=2)],
               'T1':list(combinations(ids,3)),
               'T2':[(a,b,-c) for a,b in self.pairs for c in ids]}
        self.blocks=[]
        self.groups=[]
        for name,family in words.items():
            sectors=defaultdict(list)
            for w in family:
                sectors[charge(w)].append(w)
            for sector,group in sorted(sectors.items()):
                rows=[]
                for j,b in enumerate(group):
                    for a in group[:j+1]:
                        poly=Counter(normal(adj(a)+b))
                        if name in ('T1','T2'):
                            poly.update(normal(b+adj(a)))
                        rows.append(expression(poly))
                self.blocks.append((name,len(group),make_sparse(rows,self.d)))
                self.groups.append((sector,group))
        self.trace=comb(n,2)

    def objective(self,ints):
        h=np.array(ints['h']); v=np.array(ints['v'])
        index={p:i for i,p in enumerate(self.pairs)}
        obj=[0]
        for a,b in self.coords:
            value=h[a[0]-1,b[0]-1] if len(a)==1 else v[index[a],index[b]]
            obj.append(int(value)*(1 if a==b else 2))
        return obj

    def solve(self,ints,level):
        obj=self.objective(ints)
        blocks=[(k,mat) for name,k,mat in self.blocks if name in level]
        scale=ints['scale']
        w=[self.eq]; weights=[np.ones(self.eq.shape[0])]
        cones=[clarabel.ZeroConeT(self.eq.shape[0])]
        for size,mat in blocks:
            i,j=tri(size)
            weights.append(np.where(i==j,1,sqrt(2)))
            w.append(-mat)
            cones.append(clarabel.PSDTriangleConeT(size))
        mat=sparse.vstack(w,format='csc').multiply(np.concatenate(weights)[:,None]).tocsc()
        opts=clarabel.DefaultSettings()
        opts.verbose=False
        opts.max_threads=1
        opts.tol_gap_rel=2e-10; opts.tol_gap_abs=2e-10
        opts.tol_feas=1e-10; opts.max_iter=100
        solver=clarabel.DefaultSolver(sparse.csc_matrix((self.d-1,)*2),np.array(obj[1:])/scale,
                       mat[:,1:],-mat[:,0].toarray().ravel(),cones,opts)
        ans=solver.solve()
        # Reconstruct feasible dual and primal certificates independently of solver status.
        raw_lower=self.dual(blocks,obj,scale,ans.z)
        improved=refine_dual(self,blocks,obj,scale,ans.z)
        witnesses=[(raw_lower,ans.z)]
        if improved is not None:
            witnesses.append((self.dual(blocks,obj,scale,improved),improved))
        lower,z=max(witnesses,key=lambda pair:pair[0])
        upper,mix=self.primal(blocks,obj,scale,ans.x)
        err=F(self.n*self.m+self.trace*comb(self.m,2))*F(ints['max_entry_error'])
        return dict(status=str(ans.status),iterations=ans.iterations,lower=str(lower-err),
                    upper=str(upper+err),upper_Ha=float(upper+err),lower_Ha=float(lower-err),
                    physical_integral_error=str(err),primal_mix=str(mix),solver_float=ans.obj_val,
                    dual_proposal_f64le_zlib_base85=encode(z),primal_proposal_f64le_zlib_base85=encode(ans.x),
                    dims=dict(coordinates=self.d-1,largest_PSD=max(k for k,_ in blocks)))

    def dual(self,blocks,obj,scale,dual,eq=None):
        # c + E^T y - sum B^* Z; y rounded, Z=GG^T exactly PSD.
        coeff=[int(x)*GRAM**2 for x in obj]
        eq=self.eq if eq is None else eq
        num=eq.shape[0]
        y=[int(round(a*GRAM)) for a in dual[:num]]
        accumulate(coeff,eq,[i*GRAM for i in y],scale)
        for size,mat in blocks:
            i,j=tri(size); count=len(i)
            z=np.zeros((size,size)); z[i,j]=np.array(dual[num:num+count])/np.where(i==j,1,sqrt(2))
            z[j,i]=z[i,j]; num+=count
            val,vec=np.linalg.eigh(z)
            g=np.rint((vec*np.sqrt(np.maximum(val,0)))*GRAM).astype(np.int64).astype(object)
            packed=exact_gram(g)[i,j]*np.where(i==j,1,2)
            accumulate(coeff,mat,packed,-scale)
        assert num==len(dual)
        # Both matrices have known trace and are PSD (gamma via contraction of P).
        offset=coeff[0]
        for items,tr in ((self.one,self.n),(self.pairs,self.trace)):
            diag=Counter(); radii=Counter()
            for c,(a,b) in zip(coeff[1:],self.coords):
                if len(a)!=len(items[0]):
                    continue
                if a==b:
                    diag[a]=2*c
                else:
                    radii[a]+=abs(c); radii[b]+=abs(c)
            offset+=F(tr*min(diag[a]-radii[a] for a in items),2)
        return F(offset,scale*GRAM**2)

    def primal(self,blocks,obj,scale,x):
        # Enforce all affine equalities exactly after rounding independent pair entries.
        den=POINT*(self.n-1)*len(self.pairs)*self.m
        center=np.array([0]*self.d,dtype=object); center[0]=den
        for idx,(a,b) in enumerate(self.coords,1):
            if a==b:
                center[idx]=den*(self.n if len(a)==1 else self.trace)//(self.m if len(a)==1 else len(self.pairs))
        guess=np.array([0]+[round(v*POINT)*(den//POINT) for v in x],dtype=object)
        guess[0]=den
        diag=[self.keys[a+adj(a)] for a in self.pairs]
        guess[diag[-1]]+=self.trace*den-sum(guess[diag])
        for row,(a,b) in enumerate(self.coords,1):
            if len(a)!=1:
                break
            idx,val=rowdata(self.eq,row)
            guess[row]=sum(int(v)*guess[j] for j,v in zip(idx,val) if j!=row)//(self.n-1)
        assert all(v==0 for v in imatvec(self.eq,guess))
        for power in (9,8,7,6,5,4,3,2,1,0):
            mix=10**power
            pt=guess*(mix-1)+center
            denom=den*mix
            if all(certify_psd(size,imatvec(mat,pt),denom) for size,mat in blocks):
                return F(sum(c*v for c,v in zip(obj,pt)),scale*denom),F(1,mix)
        raise ArithmeticError('no certified primal point')



def encode(numbers):
    return base64.b85encode(zlib.compress(np.asarray(numbers,dtype='<f8').tobytes(),9)).decode('ascii')


def decode(text):
    return np.frombuffer(zlib.decompress(base64.b85decode(text)),dtype='<f8')


def refine_dual(model,blocks,obj,scale,dual):
    # Fix rank-one directions from the conic solver and re-optimize their
    # nonnegative multipliers. The LP status never substitutes for verification.
    from scipy.optimize import linprog
    ne=model.eq.shape[0]
    pos=ne
    columns=[model.eq.T.toarray()]
    frames=[]
    p_ids={id(mat) for name,_,mat in model.blocks if name=='P'}
    for size,mat in blocks:
        i,j=tri(size); nt=len(i)
        factor=np.where(i==j,1,sqrt(2))
        a=np.zeros((size,size)); a[i,j]=np.array(dual[pos:pos+nt])/factor; a[j,i]=a[i,j]
        eigen,vec=np.linalg.eigh(a)
        if id(mat) in p_ids:
            # Span residual pair directions; trace multiplier permits either sign.
            eye=np.eye(size)
            a,b=np.triu_indices(size,1)
            vec=np.column_stack((vec,eye,(eye[:,a]+eye[:,b])/sqrt(2),(eye[:,a]-eye[:,b])/sqrt(2)))
        packed=(vec[i,:]*vec[j,:])*np.where(i==j,1,2)[:,None]
        columns.append(-(mat.T@packed))
        frames.append(vec)
        pos+=nt
    full=np.hstack(columns)
    lp=linprog(-full[0],A_eq=full[1:],b_eq=-np.array(obj[1:])/scale,
               bounds=[(None,None)]*ne+[(0,None)]*(full.shape[1]-ne),
               method='highs',options={'dual_feasibility_tolerance':1e-9,
                                      'primal_feasibility_tolerance':1e-9,'threads':1})
    if not lp.success:
        return None
    witness=list(lp.x[:ne]); pos=ne
    for (size,_),vec in zip(blocks,frames):
        width=vec.shape[1]
        a=(vec*np.maximum(0,lp.x[pos:pos+width]))@vec.T
        i,j=tri(size)
        witness.extend(a[i,j]*np.where(i==j,1,sqrt(2)))
        pos+=width
    return witness


@lru_cache(None)
def tri(n):
    j,i=np.tril_indices(n)
    return i,j


def rowdata(mat,k):
    sl=slice(mat.indptr[k],mat.indptr[k+1])
    return mat.indices[sl],mat.data[sl]


def imatvec(mat,point):
    values=point[mat.indices]*mat.data.astype(object)
    # prefix sums handle empty rows
    prefix=np.concatenate(([0],np.cumsum(values,dtype=object)))
    return prefix[mat.indptr[1:]]-prefix[mat.indptr[:-1]]


def accumulate(coeff,mat,values,scale):
    row=np.repeat(np.arange(mat.shape[0]),np.diff(mat.indptr))
    contrib=np.asarray(values,dtype=object)[row]*mat.data.astype(object)
    reduced=np.zeros(mat.shape[1],dtype=object)
    np.add.at(reduced,mat.indices,contrib)
    for j,a in enumerate(reduced):
        coeff[j]+=int(a)*scale


def exact_gram(g):
    # Split signed integers into base 2^25 digits. Each integer matrix product
    # accumulates strictly within int64; recombine with Python integers.
    radix=2**25
    assert g.shape[1]*(radix-1)**2 < 2**63
    a=np.asarray(g,dtype=np.int64)
    assert np.array_equal(a,g)
    sign=np.sign(a); a=np.abs(a)
    digits=[]
    while np.any(a):
        digits.append((a%radix)*sign)
        a=a//radix
    out=np.zeros((len(g),len(g)),dtype=object)
    for i,x in enumerate(digits):
        for j,y in enumerate(digits[:i+1]):
            t=x@y.T
            entry=t.astype(object)
            if i!=j:
                entry=entry+entry.T
            out+=entry*radix**(i+j)
    return out


def certify_psd(n,packed,denom):
    i,j=tri(n)
    exact=np.empty((n,n),dtype=object); exact[i,j]=packed; exact[j,i]=packed
    approx=np.array(exact/denom,dtype=float)
    # The floating-point decomposition merely proposes an integer Gram witness.
    try:
        g=np.linalg.cholesky(approx-np.eye(n)*2e-12)
    except np.linalg.LinAlgError:
        return False
    q=10**15
    gram=np.rint(g*q).astype(np.int64).astype(object)
    residual=exact*(q*q)-exact_gram(gram)*denom
    return all(residual[k,k]+abs(residual[k,k])>=sum(abs(v) for v in residual[k]) for k in range(n))


if __name__=='__main__':
    n=int(sys.argv[1]); chosen=sys.argv[2:] or LEVELS
    model=Model(12,[0,0,0,1,1,1],[0,0,0,-1,0,1],n)
    for level in chosen:
        for r in (25,12,16,20):
            ints=json.loads((ROOT/f'integrals_R{r}.json').read_text())
            start=monotonic()
            out=model.solve(ints,level)
            out.update(N=n,R=r,level=level,wall_seconds=monotonic()-start)
            (ROOT/f'{level}_N{n}_R{r}.json').write_text(json.dumps(out,indent=2)+'\n')
            print(n,r,level,out['lower_Ha'],out['upper_Ha'],out['status'],out['wall_seconds'],flush=True)
