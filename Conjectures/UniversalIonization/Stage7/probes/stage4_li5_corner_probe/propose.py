"""Batched proposals only. No floating decision can certify a merge."""
import numpy as np
from support import GRID, radial
from forest import geo, Q

I,J = np.triu_indices(5,1)
T = np.linspace(-1,1,49)
BETA = float(geo.BETA)


def dual_data(boxes, seeds):
    lo,hi = np.array(boxes,dtype=float).transpose(2,0,1)
    mid = (lo+hi)/2
    c = (1+BETA/hi**2)/4
    k,s = np.zeros((len(boxes),10)),np.zeros_like(c)
    U,V = np.zeros((2,len(boxes),5,5))
    for a,seed in enumerate(seeds):
        if seed:
            k[a],s[a],ur,vr = seed
            if ur:
                U[a,:len(ur)] = ur
            if vr:
                V[a,:len(vr)] = vr
        else:
            x,y = mid[a,I],mid[a,J]
            k[a] = (x*x+y*y+BETA)*x*y/(2*(x*x+y*y)**1.5*(c[a,I]+c[a,J]))
    A = U.transpose(0,2,1) @ U
    B = V.transpose(0,2,1) @ V
    k,s = refine(mid,c,k,s,A,B)
    k,s = np.rint(k*GRID)/GRID,np.rint(s*GRID)/GRID
    g = angular(c,k,s,A)[0]
    return lo,hi,k,s,g,B[:,I,J]


def angular(c,k,s,A):
    K = np.zeros_like(A)
    K[:,I,J] = K[:,J,I] = k
    cs = c*(1-s)
    g = -2*((cs[:,I]+cs[:,J])*k + (K @ (K*c[:,:,None])+A)[:,I,J])
    return g,K,cs


def refine(mid,c,k,s,A,B):
    # Refit child or analytic K,s for the parent's admissible c. Maximize
    # a smoothed angular minimum, with a diagonal preconditioner and backtracking.
    x,y = mid[:,I,None],mid[:,J,None]
    F = (x*x+y*y+BETA)/np.sqrt(np.maximum(1e-22,x*x+y*y-2*x*y*T))
    F -= B[:,I,J,None]*(3*T*T-1)
    w = c[:,I]+c[:,J]
    scale = 180/np.median(F[:,:,24],axis=1)[:,None,None]
    step = np.full((len(k),1),0.015)
    best = np.full(len(k),-np.inf)
    for _ in range(14):
        g,K,cs = angular(c,k,s,A)
        phi = F+g[:,:,None]*T
        mn = phi.min(axis=2,keepdims=True)
        prob = np.exp(-scale*(phi-mn))
        mass = prob.sum(axis=2,keepdims=True)
        val = (mn-np.log(mass)/scale).sum(axis=(1,2))-(c*s*s).sum(axis=1)-(w*k*k).sum(axis=1)
        E = np.zeros_like(A)
        E[:,I,J] = E[:,J,I] = (prob*T).sum(axis=2)/mass[:,:,0]
        CK = c[:,:,None]*K
        dk = -k-((cs[:,I]+cs[:,J])*E[:,I,J]+(E@CK+CK.transpose(0,2,1)@E)[:,I,J])/w
        ds = -s+(K*E).sum(axis=2)
        take = val>best
        if _ == 0:
            bk,bs,bkgrad,bsgrad = k.copy(),s.copy(),dk.copy(),ds.copy()
        else:
            for to,fr in ((bk,k),(bs,s),(bkgrad,dk),(bsgrad,ds)):
                to[take] = fr[take]
        best = np.maximum(best,val)
        step *= np.where(take[:,None],1.22,0.45)
        k,s = bk+step*bkgrad,bs+step*bsgrad
    return bk,bs


def planes(boxes,lo,hi,g,B):
    # Mean of opposing edge slopes of the four angular corner minima.
    x = np.stack([lo[:,I],hi[:,I]],axis=2)[:,:,:,None,None]
    y = np.stack([lo[:,J],hi[:,J]],axis=2)[:,:,None,:,None]
    F = (x*x+y*y+BETA)/np.sqrt(np.maximum(1e-24,x*x+y*y-2*x*y*T))
    angular_terms = g[:,:,None]*T-B[:,:,None]*(3*T*T-1)
    val = (F+angular_terms[:,:,None,None,:]).min(axis=-1)
    u = (val[:,:,1,:]-val[:,:,0,:]).mean(axis=2)/(hi[:,I]-lo[:,I])
    v = (val[:,:,:,1]-val[:,:,:,0]).mean(axis=2)/(hi[:,J]-lo[:,J])
    u,v = np.rint(u*GRID)/GRID,np.rint(v*GRID)/GRID
    # Solve the 25 Bernstein coefficient quadratics for the intercept m at
    # each sampled angle. A parabolic interpolation reduces missed minima.
    items = [radial(box[i],box[j]) for box in boxes for i,j in geo.PAIRS]
    scales = np.array([h for h,_ in items],dtype=float).reshape(-1,10,1)
    raw = np.array([rows for _,rows in items],dtype=float).reshape(-1,10,25,13)
    A,d,e,r,s,h,k,w,x,y,z,l,n = raw.transpose(3,0,1,2)
    i,j = u[:,:,None],v[:,:,None]
    p,q = r*i+h*j,s*i+k*j
    f,t = w*i*i+2*y*i*j+l*j*j,x*i*i+2*z*i*j+n*j*j
    D = d[:,:,:,None]-e[:,:,:,None]*T
    P = p[:,:,:,None]-q[:,:,:,None]*T
    H = (A-f)[:,:,:,None]+t[:,:,:,None]*T
    # Stable upper root for D>0. Remaining cases are checked exactly later.
    sq = np.sqrt(np.maximum(0,P*P+D*H))
    with np.errstate(divide="ignore",invalid="ignore"):
        cap = np.where(P>0,H/(P+sq),(sq-P)/D)
        cap = np.where(D>0,cap/scales[:,:,:,None]+angular_terms[:,:,None,:],np.inf)
    idx = np.argmin(cap,axis=-1)
    def at(offset):
        return np.take_along_axis(cap,(idx+offset).clip(0,len(T)-1)[...,None],axis=-1)[...,0]
    a,b,c = at(-1),at(0),at(1)
    with np.errstate(invalid="ignore",divide="ignore"):
        gain = (a-c)**2/(8*(a+c-2*b))
        smooth = np.where((idx>0)&(idx<len(T)-1)&np.isfinite(gain),gain,0)
    m = np.floor(((b-smooth).min(axis=2)-0.00001)*GRID)/GRID
    return u,v,m


def candidates(boxes,seeds):
    lo,hi,k,s,g,B = dual_data(boxes,seeds)
    u,v,m = planes(boxes,lo,hi,g,B)
    def quant(a):
        return [Q(round(float(x)*GRID),GRID) for x in a]
    for a,seed in enumerate(seeds):
        dual = (quant(k[a]),quant(s[a]),*(seed[2:] if seed else ([],[])))
        yield dual,list(zip(quant(u[a]),quant(v[a]),quant(m[a])))
