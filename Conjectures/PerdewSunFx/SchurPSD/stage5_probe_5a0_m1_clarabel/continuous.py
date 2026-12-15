"""Numerical integration of piecewise constant, compactly supported log-k
test functions. Includes an all-frequency contact sweep in each discretization."""
from audit import *
from primal_symmetric import shell_ft
from scipy.special import roots_legendre
def sweep(d,x,div,phase):
    op=Op(d,div,np.ones(d.n),phase,.003,1800.)
    k=op.k;g=op.g;K=op.mat(x)/g[:,None]/g
    e,V=eigh(K,check_finite=False)
    h=d.h/div;omega=np.unique(np.r_[np.linspace(0.,20.,321),np.linspace(0.,np.pi/h,401)])
    m=np.sqrt(h/(2*np.pi**2))*k**1.5
    B=e[:,None]*(V.T@(np.exp(-1j*np.log(k)[:,None]*omega)*m[:,None]))
    w=abs(B)**2
    lo=np.full(len(omega),-5.);hi=np.full_like(lo,e[0])
    for _ in range(53):
        mid=(lo+hi)/2
        f=(1-mid)-(w/(e[:,None]-mid)).sum(0)
        lo=np.where(f>0,mid,lo);hi=np.where(f>0,hi,mid)
    j=hi.argmin()
    D=np.exp(1j*omega[j]*np.log(k))
    Z=D[:,None]*K*D.conj()
    b=Z@m
    H=np.block([[np.ones((1,1)),b.conj()[None,:]],[b[:,None],Z]])
    small=eigh(H,eigvals_only=True,subset_by_index=[0,0])[0]
    return dict(div=div,phase=phase,log_step=h,n=len(k),omega_count=len(omega),omega_max=max(omega),worst_omega=omega[j],H_min=float(small),H_secular=float(hi[j]),H_zero=hi[0],K_min=e[0])
def integral(d,x,div,phase,name):
    op=Op(d,div,np.ones(d.n),phase,.003,1800.)
    k=op.k;g=op.g;K=op.mat(x)/g[:,None]/g
    step=d.h/div
    vectors=[];out={}
    for tag,lo,hi in [('entire',0,2500),('mid',10,35),('high',80,2500)]:
        a=np.flatnonzero((k>=lo)&(k<=hi))
        e,V=eigh(K[np.ix_(a,a)],subset_by_index=[0,0])
        v=np.zeros(len(k));v[a]=V[:,0]
        out[tag]=dict(K_mesh=e[0],k_peak=k[abs(v).argmax()])
        vectors.append(v)
    vectors=np.stack(vectors,axis=1)
    np.savez(name+'_window.npz',k=k,step=step,coefficients=vectors)
    # On cell i, psi = v_i / sqrt(step). We integrate the actual spline
    # density; the diagonal atom acts by multiplication, not an area weight.
    for order in [4,8]:
        nodes,weights=roots_legendre(order)
        nodes/=2; weights/=2
        diagonal=0.
        for node,wt in zip(nodes,weights):
            diagonal+=wt*(d.diagonal(k*np.exp(step*node))@x[d.groups[0]])
        direct=diagonal@np.square(vectors)
        off=np.zeros(3)
        center=k[0]*np.exp(step*np.arange(2*len(k)-1)/2)
        for a,node in enumerate(nodes):
            for b in range(a+1):
                km=center*np.exp(step*(node+nodes[b])/2)
                # For l=0 the two orders agree by reflection. For l>0
                # include both signed offsets around each separation.
                fhat=np.empty((len(km),d.nb))
                for l,I in enumerate(d.groups[1:]):
                    fhat[:,l]=shell_ft(km,d.R[I],d.D[I])@x[I]
                for l in range((d.nb+1)*div+1):
                    dif=node-nodes[b]
                    v=d.rho((l+dif)/div)
                    if a!=b:v+=d.rho((l-dif)/div)
                    jp=np.flatnonzero(v>0)
                    if not len(jp):continue
                    n=len(k)-l
                    col=fhat[l:l+2*n:2][:,jp]@v[jp]
                    off+=(1+int(l!=0))*weights[a]*weights[b]/div*(col@(vectors[:n]*vectors[l:]))
        for i,tag in enumerate(out):
            out[tag]['order_'+str(order)]=dict(diagonal=direct[i],coupling=off[i],total=(direct+off)[i])
    return out
if __name__=='__main__':
    for name in sys.argv[1:]:
        z=np.load(name+'.npz');d=Model(float(z['h']),z['J'],z['R'],z['D']);x=np.load(name+'_clean.npz')['x']
        start=time.monotonic()
        out=dict(omega=[sweep(d,x,div,phase) for div,phase in [(2,.117),(4,.337),(7,.611)]])
        out['piecewise_constant']=integral(d,x,4,.337,name);out['seconds']=time.monotonic()-start
        Path(name+'_continuous.json').write_text(json.dumps(out,indent=2,allow_nan=False));print(name,out,flush=True)
