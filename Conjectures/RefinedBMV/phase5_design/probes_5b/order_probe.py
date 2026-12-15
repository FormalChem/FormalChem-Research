"""Exact necessary constant-term check for lowering the R5 tail start."""
from finite import r5
from time import monotonic
from collections import defaultdict


def first_negative(c, n, pivot=None):
    axes = r5.axes_of(c)
    if pivot:
        for ax in axes:
            ax.sort(key=lambda z:(pivot*z[0]+z[1],z))
    x,y=([a*n+b for a,b in ax] for ax in axes)
    width=sum(map(abs,c.values())).bit_length()+2
    for r in (x,y):
        width+=(max(r)-min(r)).bit_length()*(len(r)-1)
    rx,ry=({p:i for i,p in enumerate(ax)} for ax in axes)
    a=[0]*len(x)
    # pack rows as signed integers, including crossed rates
    h=[]
    for j,t in enumerate(y):
        z=1
        for k in reversed(range(j)):
            z=1+(z*(t-y[k])<<width)
        h.append(z)
    for (i,j,p,q),v in c.items():
        a[rx[i,p]]+=v*h[ry[j,q]]
    base=1<<width
    signs=((1<<(width*len(y)))-1)//(base-1)*(base//2)
    for i,t in enumerate(x):
        z=sum(a[i:])
        if z<0 or z&signs:
            return i, next(j for j,v in enumerate(r5.coefficients(z,base,len(y)-1)) if v<0)
        for k in range(i+1,len(x)):
            a[k]*=x[k]-t
    return None


def probe():
    for name,row in r5.certificate_rows():
        base=1<<256
        co,_,_=r5.expansion(base,row,4)
        pol={k:r5.coefficients(z,base,12) for k,z in co.items()}
        def at(n):
            return {k:sum(z*n**i for i,z in enumerate(v)) for k,v in pol.items()}
        print(name,[(n,first_negative(at(n),n)) for n in (1,2,4,8,12,16,20,24,32,40,48,56,64)],flush=True)

if __name__=='__main__':
    probe()
