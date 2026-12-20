"""Out-of-fit grids. Repair by a positive piecewise-linear majorant in u,
then separately measure the remaining error on offset nodes and cover it.
Only the u-multiplied inequality is used, before division by a row scale.
"""
from dual_exchange import *
def evaluate(z,tv,uv):
    mo=Mellin();ar=Archive()
    X=z['X'];Q=z['Q'];k=z['k'];ret=[]
    for t in tv:
        # Reinsert the modulation and project the compressed solution onto raw Fourier profiles.
        G=np.tensordot(np.exp(1j*np.log(t)*z['omega']),Q,axes=1).real
        M=mo.W@G@mo.W.T
        p=ar.block(t,uv)@X[-7:]+mo.raw(t,uv).reshape(len(uv),-1)@M.ravel()
        h=np.r_[X[1:len(k)],0.]
        v=t**3*(1-X[0]*(1+t)*uv)+p-np.interp(uv,k,h,right=0.)-t**6*np.interp(t*uv,k,h,right=0.)
        ret.append(v)
    return np.array(ret)
def where(r,t,u):
    i,j=np.unravel_index(np.argmax(r),r.shape)
    return dict(positive_deficit=max(0.,float(r[i,j])),signed_max=float(r[i,j]),theta=float(t[i]),u=float(u[j]))
def mesh(z,n):
    k=z['k']
    r=np.r_[((1-np.arange(n)/n)*k[:-1,None]+(np.arange(n)/n)*k[1:,None]).ravel(),k[-1]]
    # shifted independent theta values and the two faces
    t=np.unique(np.r_[np.geomspace(1.1e-10,.11931,120),np.linspace(.120127,.99981,447),.999999,1.])
    v=np.unique(np.r_[np.geomspace(2.27e-10,.12173,81),np.linspace(.121977,.999917,316),.9999999,1.])
    u=np.r_[0.,r[:-1]+.4721*np.diff(r),np.geomspace(96.01,1.e6,23)]
    return r,t,u,v
def hold(name,n):
    z=dict(np.load(name+'.npz'))
    k,t,u,v=mesh(z,n)
    b=evaluate(z,t,k)
    base=float(z['objective']);lift=np.maximum(0,b.max(axis=0));lift[-1]=0
    delta=hat_cost(k)@lift[:-1]
    show('first',name,b.shape,where(b,t,k),'cost',base+delta, 'last',b[:,-1].max())
    c=evaluate(z,v,u)
    rem=c-np.interp(u,k,lift,right=0.)-v[:,None]**6*np.interp(v[:,None]*u,k,lift,right=0.)
    peak=np.maximum(0,rem.max(axis=0));lim=len(k)-1
    # One value per interval (offset by the leading boundary).
    a=np.zeros_like(k)
    a[:-1]=peak[1:1+lim];a[1:]=np.maximum(a[1:],peak[1:1+lim])
    a[0]=max(a[0],peak[0]);a[-1]=0.
    inc=lift+a
    def patch(b,t,u):
        return b-np.interp(u,k,inc,right=0.)-t[:,None]**6*np.interp(t[:,None]*u,k,inc,right=0.)
    post_b=patch(b,t,k);post_c=patch(c,v,u)
    # Any deficit on the far face or at u>96 is covered by an alpha increment.
    extra=0.
    for r,ts,us in [(post_b,t,k),(post_c,v,u)]:
        ix=np.flatnonzero((r>0)&(us[None,:]>0))
        if len(ix):
            i,j=np.unravel_index(ix,r.shape)
            extra=max(extra,max(r[i,j]/(ts[i]**3*(1+ts[i])*us[j])))
    extra+=1.e-12
    inc[:-1]+=1e-15*np.maximum(0,1-k[:-1]/2)
    post_b=patch(b,t,k)-extra*t[:,None]**3*(1+t[:,None])*k
    post_c=patch(c,v,u)-extra*v[:,None]**3*(1+v[:,None])*u
    rr=hat_cost(k)@inc[:-1];best=max([where(b,t,k),where(c,v,u)],key=lambda p:p['positive_deficit'])
    out=dict(name=name,iteration=int(z['iteration']),theta_train=len(z['tt']),u_train=len(z['uu']),cost=base,
          reconstructed_cost=float(z['X'][0]+z['X'][1:len(z['k'])]@hat_cost(z['k'])+np.dot(z['X'][-7:],Archive().cost)+z['Q'][:,0,0].real.sum()),
          max_training_residual=float(z['train_residual']),min_pricing_eigenvalue=float(z['min_pricing_eig']),
          first_grid=list(b.shape),second_grid=list(c.shape),first_grid_peak=where(b,t,k),second_grid_peak=where(c,v,u),
          holdout_worst=best,first_grid_repaired=base+float(delta),second_grid_peak_after_first_repair=where(rem,v,u),
          radial_increment=float(rr),alpha_increment=float(extra),both_grids_repaired=base+float(rr)+float(extra),
          signed_max_after_repair=float(max(post_b.max(),post_c.max())),rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    show(out)
    np.savez(name+'_lift.npz',k=k,inc=inc,extra=extra,t=t,v=v,u=u)
    Path(name+'_hold.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
if __name__=='__main__':hold(sys.argv[1],int(sys.argv[2]))
