"""Linear STO CI in the full span of products of two scalar singlet pairs.
T is a symmetric coefficient matrix on the ordered radial pair labels (l,i,j).
This is not the full space of all four-electron determinants.
No low-rank constraint is used in the linear Rayleigh-Ritz search.
"""
from itertools import product
from fractions import Fraction as Q
from math import lcm
import numpy as np
from scipy.linalg import eigh,block_diag
from flint import fmpz_mat
from trial import CI,radial,gaunt
from exact import counts,target

def labels(n):
    return [(a,i,j) for a,d in enumerate(n) for i,j in product(range(d),repeat=2)]
def expanded(rec):
    n=list(map(len,rec['basis']))
    def vec(A):
        return np.array([A[a][i][j] for a,i,j in labels(n)],dtype=object)
    t=sum(np.outer(vec(c),vec(d)) for c,d in rec['integer_geminals'])
    return t+t.T

def ritz(ci,scale=10**14):
    v=np.arange(ci.size)
    picks=v[v<=ci.swap]
    I,J=np.triu_indices(len(picks))
    I,J=picks[I],picks[J]
    H=[];S=[]
    for p,q in zip(I,J):
        seed=np.zeros_like(ci.V);seed[p,q]=1
        y,z=ci.act(ci.sym(seed))
        H.append(y[I,J]);S.append(z[I,J])
    m,U=eigh(np.array(S))
    B=U[:,m>1e-10]/np.sqrt(m[m>1e-10])
    eig,W=eigh(B.T@np.array(H)@B,subset_by_index=[0,0])
    seed=np.zeros_like(ci.V)
    seed[I,J]=B@W[:,0]
    # Return to raw primitives and the (2l+1) P_l angular convention.
    L=block_diag(*(np.kron(a,a)/np.sqrt(2*l+1) for l,a in enumerate(ci.A)))
    T=ci.sym(L.T@ci.sym(seed)@L)
    # Use one rounded coefficient per orbit of the within-pair and pair swaps.
    reps=np.minimum(v,ci.swap)
    raw=np.array([[round(float(T[min(i,j),max(i,j)])*scale) for j in reps]
                  for i in reps],dtype=object)
    return raw,dict(dimension=int(B.shape[1]),seeds=len(I),numeric_ritz=float(eig[0]))

def exact_tensor(base,T):
    """Full tensor expectation. The crossed matching on the spectator
    angles contracts to zero unless their two angular momenta coincide.
    All operators below are integer matrices with explicit scale factors.
    """
    b=[[(p,Q(x)) for p,x in g] for g in base]
    s,h,R=radial(b,True)
    n=list(map(len,b));M=len(T)
    blocks=[];k=0
    for m in n:blocks.append(slice(k,k+m*m));k+=m*m
    overlap=np.zeros((M,M),dtype=object)
    one=overlap.copy(); V=overlap.copy()
    JK=[];X=T.copy()
    cross=lcm(*(2*a+1 for a in range(len(n))))
    X*=cross
    for a,i in enumerate(blocks):
        m=n[a];d=2*a+1
        X[i,i]-=(cross//d)*T[i,i].reshape((m,)*4).swapaxes(1,3).reshape(m*m,m*m)
        overlap[i,i]=d*np.kron(s[a],s[a])
        one[i,i]=d*(np.kron(h[a],s[a])+np.kron(s[a],h[a]))
        for b,j in enumerate(blocks):
            if b<a:continue
            k=n[b];f=d*(2*b+1)
            w=sum(gaunt(a,b,L)*R[a,b,a,b,L] for L in range(b-a,a+b+1,2))
            V[i,j]=(f*w).transpose(0,2,1,3).reshape(m*m,k*k)
            V[j,i]=V[i,j].T
            A=f*(4*R[a,a,b,b,0].transpose(0,2,1,3)-2*w.transpose(0,3,2,1))
            JK.append((i,j,m,k,1 if a==b else 2,A.reshape(m*k,m*k),np.kron(s[a],s[b])))
    D=lcm(*(x.denominator for A in [overlap,one,V]+[u for *_,A,B in JK for u in (A,B)] for x in A.flat))
    def mat(a):return fmpz_mat(*a.shape,[int(v) for v in a.flat])
    def scaled(a):return fmpz_mat(*a.shape,[int(v.numerator)*(D//int(v.denominator)) for v in a.flat])
    def pair(x,y):return int(sum(p*q for p,q in zip(x.entries(),y.entries())))
    F=mat(T);P=mat(X);S=scaled(overlap);H=scaled(one);W=scaled(V)
    m=pair(F,S*P*S);o=2*pair(F,H*P*S)
    w=2*pair(F,W*(2*P-cross*F)*S)
    j=0
    for i,l,r,t,f,A,B in JK:
        U=mat(T[i,l].reshape(r,r,t,t).transpose(0,2,1,3).reshape(r*t,r*t))
        j+=cross*f*pair(U,scaled(A)*U*scaled(B))
    return [Q(v,cross*D**2) for v in (m,o,w,j)]

def linear_trial(base):
    ci=CI(base)
    T,info=ritz(ci)
    raw=[[(n,str(Q(str(z)))) for n,z in group] for group in base]
    m,o,w,j=exact_tensor(raw,T)
    e=(o+w+j)/m
    keys=[(a,i,j) for a,i,j in labels(ci.dims) if i<=j]
    print('linear CI',ci.dims,info,float(e),flush=True)
    selected=np.arange(ci.size)
    selected=selected[selected<=ci.swap]
    return dict(basis=raw,unique_pair_labels=keys,integer_T=T[np.ix_(selected,selected)].tolist(),
                energy=str(e),numerator=str(e.numerator),denominator=str(e.denominator),
                Ha=float(e),mass=str(m),one_body=str(o),within=str(w),between=str(j),passes=m>0 and e<=target,
                target_minus_energy=str(target-e),**counts(raw),**info)

def confirm(rec):
    m,o,w,j=exact_tensor(rec['basis'],expanded(rec))
    return dict(energy=str((o+w+j)/m),agrees_fraction=all(Q(rec[key])==v for key,v in zip(
        ('mass','one_body','coulomb_within_minus_cycle_edges','coulomb_between_minus_cycle_diagonals'),
        (m,o,w,j))))
def replay_linear(rec):
    idx={tuple(k):i for i,k in enumerate(rec["unique_pair_labels"])}
    ix=[idx[a,min(i,j),max(i,j)] for a,i,j in labels(list(map(len,rec["basis"])))]
    T=np.array(rec["integer_T"],dtype=object)[np.ix_(ix,ix)]
    m,o,w,j=exact_tensor(rec["basis"],T)
    E=(o+w+j)/m
    return dict(energy=str(E),agrees_fraction=str(E)==rec["energy"],positive_mass=m>0,passes=m>0 and E<=target)

if __name__=='__main__':
    import json
    from pathlib import Path
    data=json.loads(Path(__file__).with_name('results.json').read_text())
    for key,rec in data["linear_ci"].items():
        print(key,replay_linear(rec))
    for key,rec in data["trials"].items():
        if rec["passes"]:print(key,confirm(rec))
