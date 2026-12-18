"""Replay the two sides of the crossing. Export the individual priced directions."""
import csv, json
import numpy as np
from scipy.linalg import eigvalsh
from solve import Model

def main():
    data=np.load('continued_crossing.npz')
    rays,om=data['rays'],data['omegas']
    trace=json.loads(str(data['trace']))
    nprev=trace[-2]['nray']
    model=Model(**json.loads(str(data['kw'])))
    for f in om: model.add_symbol(f)
    for v in rays[:nprev]: model.add_ray(v)
    before,p,du,rc=model.lp()
    H=model.form(before)
    for v in rays[nprev:]: model.add_ray(v)
    after,price,du,rc=model.lp()
    rayp=price[-len(rays):]
    np.savez_compressed('before_after.npz',before=before,after=after,dual=price,rays=rays,omega=om,edges=model.edges,kw=data['kw'])
    bands=np.sqrt(np.exp(model.edges[1:]+model.edges[:-1]))
    rows=[]
    for offset,v in enumerate(rays[nprev:],nprev):
        power=v[1:]**2
        q=bands[np.searchsorted(np.cumsum(power),np.array([.10,.50,.90])*power.sum())]
        old=float(v@H@v)
        row=dict(ray=offset+1,contact=float(v[0]),k10=q[0],k50=q[1],k90=q[2],rayleigh_before=old,price_after=rayp[offset],priced_deficit=-old*rayp[offset])
        rows.append(row)
    with open('crossing_rays.csv','w',newline='') as out:
        writer=csv.DictWriter(out,fieldnames=rows[0].keys())
        writer.writeheader(); writer.writerows(rows)
    print('replayed E before, after',model.e@before,model.e@after)
    print('diagonal mass before, after',before[:model.d].sum(),after[:model.d].sum())
    print('all active symbol prices at crossing',np.count_nonzero(price[len(model.base):len(model.base)+len(om)]))
    for row in sorted(rows,key=lambda r:-r['priced_deficit'])[:6]: print('crossing direction',json.dumps(row))
    # Replay with just one new direction then the other new directions separately.
    orig=model.cutrows[:]; rhs=model.rhs[:]
    win=max(rows,key=lambda r:r['priced_deficit'])['ray']-1
    for name,ix in [('only highest priced deficit',[win]),('all but highest priced deficit',[i for i in range(nprev,len(rays)) if i!=win]),('only new contact-free rays',[i for i in range(nprev,len(rays)) if rays[i,0]==0]),('only new nonzero-contact rays',[i for i in range(nprev,len(rays)) if rays[i,0]!=0])]:
        select=list(range(len(om)+nprev))+[len(om)+i for i in ix]
        model.cutrows=[orig[i] for i in select];model.rhs=[rhs[i] for i in select]
        w,price,du,rc=model.lp()
        print('ablation',name,'E',model.e@w,'dual',du)
    # Re-evaluate the reference weights on a denser M grid and Galerkin space;
    # label and radial basis are unchanged. Analytic label moments for A and E.
    kw=json.loads(str(data['kw']))
    kw.update(h=kw['h']/2,order=10,rn=700,analytic=True)
    finer=Model(**kw)
    for tag,w in [('before',before),('after',after)]:
        symbol=2*w[:finer.d].sum()+finer.symbol(np.linspace(0,80,16001))@w[finer.d:].reshape(finer.ns,-1).sum(axis=1)
        hh=finer.form(w)
        hmin=float(eigvalsh(hh,subset_by_index=[0,0])[0])
        m=finer.base[1:]@w
        A=finer.base[0]@w
        print('validation',tag,'E',finer.e@w,'A',A,'Mmax',m.max(),'r',finer.rr[m.argmax()],'minH',hmin,'minSymbol0to80',symbol.min())
if __name__=='__main__': main()
