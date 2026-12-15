"""Seek a short homogeneous test using Gaussian profiles in the actual continuum."""
import json, itertools
import numpy as np
from scipy.linalg import eigh
from solve import Model, quad, NORM, vals
from profiles import GAUSS

def matrix(model,w,sig):
    v=sig**2
    s,ws=quad(np.arange(200)*.025,(np.arange(200)+1)*.025,5)
    s=s.ravel()
    weights=np.maximum(0,1-np.abs(s[:,None]-model.labels)/model.labels[1])@w[model.d:].reshape(model.ns,model.j)
    weights*=ws.ravel()[:,None]
    t=np.exp(-s)
    shifts=np.array([law.r if law.kind=='shell' else 0 for law in model.off])
    std=np.array([law.d if law.kind=='shell' else law.r for law in model.off])
    se=np.geomspace(.00001,4000,401)
    k,dk=quad(se[:-1],se[1:],6)
    k=k.ravel(); dk=dk.ravel()
    dft=vals(model.di,'ft',k)@w[:model.d]
    psi=np.exp(-.5*v[:,None]*k**2)
    H=(psi*(2*dft*k**2*dk/NORM**2))@psi.T
    for i,x in enumerate(v):
        for j in range(i+1):
            ab=0.
            for a,b in ((x,v[j]),(v[j],x)):
                var=std[None,:]**2+a+b/t[:,None]**2
                ab+=np.sum((weights*t[:,None]**2)*(GAUSS/var**1.5)*np.exp(-.5*shifts[None,:]**2/var))
            H[i,j]+=ab
            if i!=j: H[j,i]=H[i,j]
    gram=GAUSS/(v[:,None]+v[None,:])**1.5
    return H,gram

def main():
    data=np.load('before_after.npz')
    model=Model(**json.loads(str(data['kw'])))
    sig=np.array([.035,.06,.09,.125,.16,.2,.25,.3,.38,.47,.58,.75,.95,1.2,1.6,2.2])
    H,G=matrix(model,data['before'],sig)
    for size in (2,3,4):
        best=(0,None,None)
        for ids in itertools.combinations(range(len(sig)),size):
            ix=np.ix_(ids,ids)
            e,z=eigh(H[ix],G[ix],subset_by_index=[0,0])
            if e[0]<best[0]: best=(e[0],ids,z[:,0])
        if best[1] is not None:
            ids=list(best[1]); c=best[2]/max(abs(best[2]))
            rounded=np.round(c,4)
            print('Gaussian widths',sig[ids],'coefficients',rounded,'Rayleigh numerator',rounded@H[np.ix_(ids,ids)]@rounded,'normalized minimum',best[0],flush=True)
            np.savez_compressed('gaussian_negative.npz',sig=sig[ids],coeff=rounded)
            break
    else: print('no negative homogeneous Gaussian combination found at sizes 2 through 4')
if __name__=='__main__': main()
