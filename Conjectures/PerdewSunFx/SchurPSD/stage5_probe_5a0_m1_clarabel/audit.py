"""Offset quadrature, all-band and windowed Rayleigh tests, finite mesh sanitation."""
from primal_sdp import *
from scipy.linalg import eigh
from scipy.optimize import minimize_scalar
def spectrum(op,x,save=None):
    k=op.k;g=op.g;Z=op.mat(x)
    K=Z/g[:,None]/g
    m=np.sqrt(np.log(k[1]/k[0])/(2*np.pi**2))*k**1.5
    b=K@m
    H=np.block([[np.ones((1,1)),b[None,:]],[b[:,None],K]])
    def small(A):
        return float(eigh(A,subset_by_index=[0,0],eigvals_only=True,check_finite=False)[0])
    eig,v=eigh(H,subset_by_index=[0,0],check_finite=False)
    if save:np.savez(save,k=k,psi=v[1:,0],contact=v[0,0])
    out=dict(H=float(eig[0]),K=small(K),scaled_K=small(Z),peak_k=float(k[np.argmax(abs(v[1:,0]))]),d0=m@b,n=len(k),k_min=min(k),k_max=max(k))
    for l,h in [(0,10),(10,35),(10,100),(35,100),(80,2000)]:
        ix=np.flatnonzero((k>=l)&(k<=h))
        if len(ix):out['K_%d_%d'%(l,h)]=small(K[np.ix_(ix,ix)])
    return out
def run(name):
    start=time.monotonic();z=np.load(name+'.npz')
    d=Model(float(z['h']),z['J'],z['R'],z['D'])
    x=z['x'];meta=json.loads(Path(name+'.json').read_text());g=meta['grid']
    op=Op(d,g['div'],np.ones(d.n),g['phase'],g['min_k']*1.00001,g['max_k']*.99999)
    # Recover the exact lattice index interval (phase added after floor/ceil).
    step=d.h/g['div']
    op=Op(d,g['div'],np.ones(d.n),g['phase'],g['min_k']*np.exp((.5-g['phase'])*step),g['max_k']*np.exp((-.5-g['phase'])*step))
    assert np.allclose(op.k,z['ktrain'])
    _,C=bands(op,d.n)
    r=np.unique(np.r_[0,np.arange(.001,.125,.002),np.arange(.125,.38,.004),np.arange(.38,1.7,.006),np.arange(1.7,3.2,.025)])
    M=d.M(r,12)
    k=np.r_[np.arange(0,105,.16),np.geomspace(105,1700,280)]
    om=np.linspace(0,np.pi/d.h,521)
    dg=d.diagonal(k)
    q=np.maximum(x,0.)
    a=d.groups[0];base=np.zeros(d.n);base[-1]=1.
    need=max(-min((dg@q[a])/dg[:,-1]),-min(d.symbol(om)@q)/2,0.)
    D=np.sqrt(op.mat(base).diagonal())
    need=max(need,-np.linalg.eigvalsh(op.mat(q)/D[:,None]/D)[0],0)
    q[-1]+=need+1e-11
    scale=max(d.A@q,max(M@q),sum(abs(C@q)),1.)*(1+2e-12);q/=scale
    out=dict(training_raw=spectrum(op,x),sanitized=dict(energy=d.E@q,added_diagonal=need+1e-11,scale=scale,minweight=min(q),A=d.A@q,M=max(M@q),symbol=min(d.symbol(om)@q),diagonal=min(dg@q[a]),contact_bound=sum(abs(C@q)),spectrum=spectrum(op,q)))
    np.savez(name+'_clean.npz',x=q)
    r=np.r_[np.arange(0.,.1,.00018),np.arange(.1,.9,.00042),np.arange(.9,3.4,.003)]
    Mr=d.M(r,15)
    kd=np.r_[np.arange(.016,150,.038),np.geomspace(150.05,3200,2601)]
    dd=d.diagonal(kd)
    for name2,w in [('raw',x),('clean',q)]:
        m=Mr@w;di=dd@w[a]
        ms=np.bincount(d.J,weights=w)
        def sym(p):
            return 2*(ms[0]+np.sinc(p/(2*np.pi))**4*(np.cos(p[...,None]*d.inds)@ms[1:]))
        p=np.linspace(0,np.pi,40001);s=sym(p);i=s.argmin()
        opt=minimize_scalar(sym,bounds=(p[max(0,i-1)],p[min(i+1,len(p)-1)]),method='bounded')
        out[name2]=dict(M=max(m),r=r[m.argmax()],r_count=len(m),min_diagonal=min(di),diagonal_k=kd[di.argmin()],k_count=len(kd),min_symbol=min(s[i],opt.fun),symbol_count=len(s),spectra=[])
    print(name,out,flush=True)
    for div,phase in [(2,.117),(4,.337),(7,.611)]:
        op=Op(d,div,np.ones(d.n),phase,.003,1800.)
        for name2,w in [('raw',x),('clean',q)]:
            spc=spectrum(op,w,name+'_'+name2+'_psi'+str(div))
            spc.update(div=div,phase=phase,log_step=d.h/div)
            out[name2]['spectra'].append(spc)
            print(div,name2,spc,flush=True)
    out['seconds']=time.monotonic()-start
    Path(name+'_audit.json').write_text(json.dumps(out,allow_nan=False,indent=2))
if __name__=='__main__':
    for name in sys.argv[1:]:run(name)
