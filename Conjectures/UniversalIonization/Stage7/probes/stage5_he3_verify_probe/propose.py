"""Initial multi-exponent candidate, used as a seed for refine.py."""
from multi import *
from verify import verify_multi
data=[((0, 0, 0), 2.109777), ((0, 0, 1), 1.785341), ((1, 0, 0), 2.398002), ((0, 2, 0), 2.023961), ((0, 0, 2), 2.188044), ((0, 0, 0), 2.286472), ((0, 2, 1), 2.839398), ((0, 0, 4), 4.142935), ((0, 0, 1), 2.306447), ((0, 2, 2), 3.345253), ((4, 0, 0), 2.244061), ((1, 0, 2), 2.568633), ((0, 0, 3), 3.365512), ((2, 0, 3), 2.649725), ((3, 2, 0), 3.124971), ((3, 2, 0), 2.087986), ((0, 0, 0), 13.904093), ((0, 4, 1), 2.387486), ((0, 2, 1), 1.990964), ((0, 4, 0), 2.158178), ((1, 0, 2), 4.674908), ((0, 2, 3), 3.765885)]
def evaluate(ker,ms,aa,digits=8):
    idx=np.arange(len(ms))
    r,s=matrix(ker,idx,np.array(aa,float))
    f=1/np.sqrt(np.diag(s))
    w,v=eigh(r*f[:,None]*f[None,:],s*f[:,None]*f[None,:])
    c=v[:,0]*f
    terms=[(*m,a,round(x/c[0]*10**digits)) for m,a,x in zip(ms,aa,c)]
    res=verify_multi(terms)
    print(w[0],*[float(res[k]) for k in ['energy','temple_lower']],float(res['variance_interval'][1]),res["pass_floor"])
    return terms
if __name__=='__main__':
    ms,a=zip(*data)
    ker=kernels(ms)
    for d in (1000,100,50,20,10):
        t=evaluate(ker,ms,[Q(round(x*d),d) for x in a])
        if d==100: print(t)
