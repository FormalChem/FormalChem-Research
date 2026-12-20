"""Refine an initial support by adding and dropping modes. Floating proposals only."""
from propose import *
import multi
multi.beta=-Q(5,2)
ms=modes(5)
ker=kernels(ms)
ii=np.array([ms.index(m) for m,a in data])
aa=np.array([a for m,a in data])
aa,err=opt(ker,ii,aa,1000)
def show():
    print(err,[(ms[i],round(float(x),6)) for i,x in zip(ii,aa)],flush=True)
show()
grid=np.array([1.2,1.45,1.7,1.9,2.,2.2,2.5,2.9,3.4,4.,5.,7.,10.,14.])
xx=np.repeat(np.arange(len(ms)),len(grid))
yy=np.tile(grid,len(ms))
for step in range(10):
    ids=np.r_[ii,xx];exps=np.r_[aa,yy]
    L=select(ker,ids,exps,24,list(range(22)))
    jj=ids[L]
    bb,val=opt(ker,jj,exps[L],500)
    for n in [24,23]:
        opts=[]
        for k in range(n):
            I=np.delete(jj,k); B=np.delete(bb,k)
            try:
                B,v=opt(ker,I,B,30)
                if -2e-5<v<0.01: opts.append((v,k,B))
            except ValueError: pass
        v,k,bb=min(opts)
        jj=np.delete(jj,k)
        bb,v=opt(ker,jj,bb,400)
    if v>=err-1e-10: break
    ii,aa,err=jj,bb,v
    show()
