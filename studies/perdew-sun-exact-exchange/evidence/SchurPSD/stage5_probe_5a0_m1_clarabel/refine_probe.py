"""Recompute hats at refined radii, keeping the spectral factors unchanged."""
from holdout import *
def refine(name):
    start=time.monotonic();z=np.load(name+'_lift.npz')
    data=dict(z);data['k']=z['original_k']
    cost,k,h,alpha,calc=unroll(data)
    kk=z['k'];old=z['h'];delta=float(z['alpha']-alpha)
    part=np.flatnonzero((k[:-1]>=.15)&(k[:-1]<1.85))
    new=np.unique(np.r_[kk,(k[part,None]+np.diff(k)[part,None]*np.arange(8)/8).ravel()])
    idx=np.flatnonzero((new>k[part[0]])&(new<k[part[-1]+1]))
    ts=np.unique(np.r_[np.geomspace(.0001,.045,220),np.linspace(.045,.30,601),np.linspace(.30,1.,901),.9999,.999999])
    us=new[idx]
    pad=np.interp(new,kk,old)
    values=pad.copy()
    raw=calc(ts,us)
    F=raw+np.interp(us,k,h)+ts[:,None]**6*np.interp(ts[:,None]*us,k,h)-delta*ts[:,None]**3*(1+ts[:,None])*us
    for l,j in enumerate(idx):
        x=ts*new[j];left=new[j-1]
        frac=np.maximum(0.,(x-left)/(new[j]-left))
        prev=(1-frac)*np.interp(x,new[:j],values[:j])
        low=np.max((F[:,l]-ts**6*prev)/(1+ts**6*frac))
        safety=(3.e-7+8.e-7*np.clip((.75-new[j])/.45,0,1))*np.clip((1.94-new[j])/.22,0,1)
        values[j]=max(low,0.)+safety
    values=.91*values+.09*pad
    inc=hat_cost(new)@values[:-1]-hat_cost(k)@h[:-1]
    extra=values-np.interp(new,k,h,right=0.)
    def check(t,u):
        q=calc(t,u)
        cor=np.interp(u,new,extra,right=0.)+t[:,None]**6*np.interp(t[:,None]*u,new,extra,right=0.)+delta*t[:,None]**3*(1+t[:,None])*u
        return dict(raw=peak(q,t,u),post=peak(q-cor,t,u))
    t=np.unique(np.r_[np.geomspace(2.32e-10,.007,99),np.geomspace(.0071,.03731,73),np.linspace(.03761,.12631,163),np.linspace(.12583,.99978,451),np.linspace(.195731,.243761,95),.99999937,1.])
    u=np.r_[0.,new[:-1]+.5217*np.diff(new),np.geomspace(1035.,1e5,21)]
    a=check(t,u)
    t=np.unique(np.r_[np.geomspace(1e-16,.0121,198),np.linspace(.01213,.999937,657),.9999991,1.])
    u=np.r_[0.,new[:-1]+.22813*np.diff(new),np.geomspace(1033.1,1e6,69)]
    b=check(t,u)
    info=dict(objective=cost,repair_grid=[len(ts),len(us)],hat_increment=inc,alpha_increment=delta,knots=len(new),repaired_objective=cost+inc+delta,holdout=a,secondary=b,seconds=time.monotonic()-start)
    print(info,flush=True)
    Path(name+'_refined.json').write_text(json.dumps(info,allow_nan=False,indent=2))
    np.savez(name+'_refined.npz',k=new,h=values,alpha=alpha+delta)
if __name__=='__main__':refine(sys.argv[1])
