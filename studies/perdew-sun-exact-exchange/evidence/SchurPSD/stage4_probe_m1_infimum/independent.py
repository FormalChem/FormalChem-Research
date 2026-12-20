"""A third, offset mesh evaluating the already frozen repair. No coefficient changes."""
from holdout import *
name='ex2'
z=dict(np.load(name+'.npz'));h=dict(np.load(name+'_lift.npz'))
k=z['k']
t=np.unique(np.r_[np.geomspace(1.76e-11,.133371,65),np.linspace(.138731,.99933,261),1.-np.geomspace(1.e-10,7.e-3,22),1.])
u=np.unique(np.r_[0,k[:-1]+.3177*np.diff(k),k[:-1]+.8395*np.diff(k),np.geomspace(1.e-7,.11,110),np.geomspace(90.,2e6,30)])
b=evaluate(z,t,u)
rem=b-np.interp(u,h['k'],h['inc'],right=0.)-t[:,None]**6*np.interp(t[:,None]*u,h['k'],h['inc'],right=0.)-h['extra']*t[:,None]**3*(1+t[:,None])*u
out=dict(mesh=list(b.shape),unmodified=where(b,t,u),frozen_two_mesh_repair=where(rem,t,u),positive_count=int(np.sum(rem>0)),larger_than_1e_8=int(np.sum(rem>1.e-8)))
# All three sampled sets can be covered without touching the PSD factors.
# A nonnegative piecewise-linear additional majorant is zero beyond 96.
a=np.zeros_like(h['inc']);p=np.maximum(0,rem.max(axis=0));j=np.searchsorted(h['k'],u,side='right')-1
idx=j<len(a)-1
np.maximum.at(a,j[idx],p[idx]);np.maximum.at(a,j[idx]+1,p[idx])
a[-1]=0.
excess=rem-np.interp(u,h['k'],a,right=0.)-t[:,None]**6*np.interp(t[:,None]*u,h['k'],a,right=0.)
i,j=np.nonzero(excess>0)
da=1.e-12
if len(i):da+=float(max(excess[i,j]/(t[i]**3*(1+t[i])*u[j])))
cost=hat_cost(h['k'])@a[:-1]+da
out.update(three_grid_increment=float(cost),three_grid_cost=float(json.load(open('ex2_hold.json'))['both_grids_repaired']+cost),
           residual_after_increment=where(excess-da*t[:,None]**3*(1+t[:,None])*u,t,u))
np.savez('three_grid_lift.npz',k=h['k'],inc=a+h['inc'],extra=da+h['extra'],t=t,u=u)
print(out)
Path('independent.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
