"""Cutting planes on the entire symmetric shell dictionary. These caps remain
numerical, conditional on the dictionary and quadrature. No feasibility assumed."""
from primal_symmetric import *
from blas_limits import local_serial
import warnings
from scipy.optimize import linprog
from scipy.linalg import eigh
local_serial()
warnings.filterwarnings('ignore',message='Unrecognized options.*')
def separate(op,x,addall=False):
    K=op.mat(x);g=op.g;raw=K/g[:,None]/g
    k=op.k;n=len(k);m=np.sqrt(np.log(k[1]/k[0])/(2*np.pi**2))*k**1.5
    B=raw@m
    H=np.block([[np.array([[1.]]),B[None,:]],[B[:,None],raw]])
    report={};rays=[]
    for name,mat,filt in [('contact',H,None),('K',raw,None),('scaled',K,None),('mid',raw,(k>=10)&(k<=100)),('low',raw,k<=12),('high',K,k>=80)]:
        ii=np.arange(len(mat)) if filt is None else np.flatnonzero(filt)
        E,V=eigh(mat[np.ix_(ii,ii)],subset_by_index=[0,min(3,len(ii)-1)])
        report[name]=float(E[0])
        if E[0]>=0:continue
        for ev,v in zip(E,V.T):
            if ev>=-1e-12:continue
            z=np.zeros(len(mat));z[ii]=v
            # profile normalized in log-unitary coordinates, with contact
            if name=='contact':w=z[0];z=z[1:]/g
            elif mat is raw:w=0.;z=z/g
            else:w=0.
            rays.append((w,z))
    if not rays:return report,None,None
    v=np.array([z for w,z in rays])
    a=np.array([w for w,z in rays]);col=np.zeros((len(v),len(x)))
    w=a[:,None]*(m/g)
    for l,I,B in op.parts:
        b=n-l
        coeff=v[:,:b]*v[:,l:]+v[:,:b]*w[:,l:]+w[:,:b]*v[:,l:]
        col[:,I]+=(1+int(l>0))*coeff@B
    return report,-col,a**2
def run(tag,steps):
    start=time.monotonic()
    J,R,D=params(.115,23,.066,.065)
    d=Model(.115,J,R,D)
    r=np.unique(np.r_[0,np.arange(.001,.15,.002),np.arange(.15,1.5,.006),np.arange(1.5,3,.035)])
    M=d.M(r);om=np.linspace(0,np.pi/d.h,401)
    k=np.unique(np.r_[np.arange(0,110,.23),np.geomspace(110,1300,311)])
    diag=np.zeros((len(k),d.n))
    diag[:,d.groups[0]]=d.diagonal(k)
    L=np.vstack([d.A,M,-d.symbol(om),-diag])
    b=np.r_[np.ones(len(r)+1),np.zeros(len(k)+len(om))]
    cond=1/np.maximum(1,M.max(axis=0))
    ops=[Op(d,3,np.ones(d.n),phase=.273,lo=.015,hi=1250.)]
    used=np.r_[np.arange(len(r)+1),len(r)+1+np.arange(len(om))[::7],len(r)+1+len(om)+np.arange(len(k))[::6]]
    def solve(L,b,ids):
        C=L*cond;sc=np.maximum(abs(C).max(axis=1),1.e-11)
        C/=sc[:,None];rhs=b/sc
        for _ in range(100):
            sol=linprog(-d.E*cond,A_ub=csr_matrix(C[ids]),b_ub=rhs[ids],bounds=(0,None),method='highs',options={'threads':1,'primal_feasibility_tolerance':1.e-8,'dual_feasibility_tolerance':1.e-8})
            if not sol.success:raise ArithmeticError(sol.message)
            cost=C@sol.x-rhs
            bad=np.flatnonzero(cost>2.e-7)
            if len(bad)==0:return sol.x*cond,ids[sol.slack<2.e-5]
            ids=np.unique(np.r_[ids,bad[np.argsort(cost[bad])[-120:]]])
        raise ArithmeticError('linear solve')
    for it in range(steps+1):
        x,used=solve(L,b,used)
        spec,rows,rhs=separate(ops[0],x)
        print('iter',it,'elapsed',round(time.monotonic()-start,2),'E',d.E@x,'A',d.A@x,'M',max(M@x),'symbol',min(d.symbol(om)@x),'rows',len(b),spec,flush=True)
        np.savez(tag+'.npz',x=x,J=J,R=R,D=D,h=d.h,A=d.A@x,E=d.E@x,iteration=it)
        if rows is None:break
        used=np.r_[used,np.arange(len(b),len(b)+len(rows))]
        L=np.vstack([L,rows]);b=np.r_[b,rhs]
        if time.monotonic()-start>162:break
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
