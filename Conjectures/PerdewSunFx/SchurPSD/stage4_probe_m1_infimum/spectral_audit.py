"""Independent refinement, no optimization. The finite Nyström diagnostics
are not lower bounds. Report both compressed H and homogeneous subbands."""
from primal_cuts import *
def audit(name):
    z=np.load(name+'.npz');d=Model(float(z['h']),z['J'],z['R'],z['D']);x=z['x']
    r=np.r_[np.arange(0.,.1,.00018),np.arange(.1,.9,.00042),np.arange(.9,3.4,.003)]
    m=d.M(r,15)@x
    mass=np.bincount(d.J,weights=x)
    def symbol(p):
        return 2*(mass[0]+np.sinc(p/(2*np.pi))**4*(np.cos(p[...,None]*d.inds)@mass[1:]))
    p=np.linspace(0,np.pi,40001);s=symbol(p);j=s.argmin()
    opt=minimize_scalar(symbol,method='bounded',bounds=(p[max(0,j-1)],p[min(len(p)-1,j+1)]),options={'xatol':1.e-12})
    # Periodic cosine sum. For any fixed phase, the fundamental interval
    # gives the largest sinc^4; the diagonal is unchanged. Everywhere else,
    # S is between this value and 2*mass[0]. Bound slope via convolution.
    slope=2*np.sum((d.inds+2)*mass[1:])
    report=dict(name=name,E=float(d.E@x),A=float(d.A@x),M_max=float(m.max()),M_where=float(r[m.argmax()]),M_violation=max(0,float(m.max()-1)),M_grid=len(m),
                symbol_refined_min=float(min(opt.fun,s[j])),omega=float(opt.x/d.h),symbol_grid=len(s),symbol_Lipschitz_lower_float=float(min(2*mass[0],min(s)-slope*np.pi/80000)),spectra=[])
    for div,phase in [(2,0.),(4,.337),(7,.611)]:
        op=Op(d,div,np.ones(d.n),phase,.003,1800.)
        spec,_,_=separate(op,x)
        spec.update(dict(div=div,phase=phase,dimension=op.n+1,logk_step=d.h/div,k_min=float(op.k[0]),k_max=float(op.k[-1])))
        report['spectra'].append(spec)
    print(report,flush=True)
    Path(name+'_audit.json').write_text(json.dumps(report,indent=2,allow_nan=False)+'\n')
if __name__=='__main__':
    for name in sys.argv[1:]:audit(name)
