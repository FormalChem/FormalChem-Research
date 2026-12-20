from local import *
from scipy.special import eval_legendre
def diagnose(f,N,n=192,L=32):
    S=ShellDual(f,N,n)
    x=None
    for lab in ['mu','screen','ring','QG']:
        report,x=S.solve(lab,x)
    r,m,a,_=nodes(f,N,n)
    u=x[:n]; t=n+len(S.modes)
    v=.5*(u[:,None]+u)+(S.windows.T*x[t:])@S.windows-(S.modes.T*x[n:t])@S.modes
    cut=np.clip(.5/np.maximum(v,1e-30),S.lo,S.hi)
    z=np.clip((r[:,None]**2+r**2-cut**2)/S.den,-1,1)
    eig=[]; dip=None;record=None; emin=0
    for l in range(L+1):
        b=(1-z)*.5 if l==0 else (eval_legendre(l-1,z)-eval_legendre(l+1,z))/(2*(2*l+1))
        M=np.sqrt(S.mm)*b
        e,V=np.linalg.eigh(M)
        if e[0]<emin:
            emin=e[0]; record=dict(ell=l,multiplicity=2*l+1,eigenvalue=e[0],peak_r=r[np.argmax(abs(V[:,0]))],rms_r=np.linalg.norm(r*V[:,0]),radial_sign_changes=int(np.sum(V[1:,0]*V[:-1,0]<0)))
        if l==1:
            dip=dict(min_eig=e[0],max_eig=e[-1],constant_radial_test=m@b@m/N,peak_r=r[np.argmax(abs(V[:,-1]))])
        eig.append([float(e[0]),float(e[-1])])
    return dict(case=f,N=N,order=n,refit=report,modes=eig,dipole=dip,worst=record,minimum_cap_slack=np.min(gates.capacity(S.windows@m)-np.sum((S.windows@(S.mm*(1-z)/2))*S.windows,axis=1)))
if __name__=='__main__':
    for f,N in CASES:
        d=diagnose(f,N)
        print(f,N,d['worst'],d['dipole'],d['modes'][:5],flush=True)
