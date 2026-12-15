"""Physical checks of both sides of every free matrix inequality at eight frequencies."""
import json
from pathlib import Path
import numpy as np
from scipy.spatial.distance import cdist
from scipy.special import sici
from scipy.stats import qmc
from operator_checks import Radial,Cubical,orbital
OUT=Path(__file__).resolve().parent
MARKS=np.array([.1,.24,.43,.64,.90,1.24,1.85,3.1])
KS=[0,2.5,5,7.5,11,16,23,34]
def ensemble(d,n=256):
    points=d.point(qmc.Sobol(4,scramble=True,seed=723).random_base2(int(np.log2(n))))
    points=points[np.argsort(points[:,0])]
    if isinstance(d,Radial):
        ids=np.minimum((np.linalg.norm(points,axis=1)*len(d.d)).astype(int),len(d.d)-1)
        rho=d.d[ids]
    else:
        ids=np.clip(((points+1)/d.h).astype(int),0,d.n-1)
        rho=d.d[ids[:,0],ids[:,1],ids[:,2]]
    a=rho**(1/3)
    I=d.N*np.mean(a)
    dt=(np.arange(n)[:,None]-np.arange(n))/n
    A=orbital(dt,d.N)*(d.N/n)
    weight=np.abs(A)**2/(2*I)
    r=cdist(points,points);templates=a[None,:,None]/MARKS[:,None,None]
    D=np.diag(1/MARKS[:-1]-1/MARKS[1:])/2
    stored=[]
    for k in KS:
        z=k*r
        kernels=sici(z[None,:,:]*templates)[0] if k else np.zeros((len(MARKS),n,n))
        kernels=np.divide(kernels,z,out=np.broadcast_to(templates,kernels.shape).copy(),where=z>0)
        M=np.zeros((len(MARKS)-1,)*2)
        for i in range(len(M)):
            for j in range(i,len(M)):
                l1,l2=templates[i+1],templates[j+1].T
                h1,h2=templates[i],templates[j].T
                use=np.minimum(h1,h2)>np.maximum(l1,l2)
                lo=np.where(l1>l2,kernels[i+1],kernels[j+1].T)
                hi=np.where(h1<h2,kernels[i],kernels[j].T)
                M[i,j]=M[j,i]=np.sum(np.where(use,hi-lo,0)*weight)
        stored.append([np.linalg.eigvalsh(M)[0],np.linalg.eigvalsh(D-M)[0]])
    ev=np.linalg.eigvalsh(A)
    return {'spectrum':[ev.min(),ev.max()],'N':d.N,'I_quadrature':I,
            'max_phase_discrepancy':np.max(abs(d.phase(points)-(np.arange(n)+.5)/n)),
            'lower_and_upper_matrix_minima':stored,'minimum_both':np.min(stored)}
def main():
    data=json.loads((OUT/'bathtub.json').read_text());nested=json.loads((OUT/'nested.json').read_text())
    adv=data['three_d_search']['parameters'];parameters=nested['three_d']['parameters']
    out={}
    # rho=1, momentum-space ball overlap at displacement k*s gives the exact Fourier
    # transform of |gamma|^2. All cross marks vanish, so only diagonals are needed.
    kf=(6*np.pi**2)**(1/3)
    bulk=[]
    for k in KS:
        lo=1/MARKS[1:];hi=1/MARKS[:-1]
        if k==0: z=(hi-lo)/2
        else:
            c=k/(2*kf);f=lambda y:y-3*c*y**2/4+c**3*y**4/8
            z=(f(np.minimum(hi,1/c))-f(np.minimum(lo,1/c)))/2
        bulk.append([min(z),min((hi-lo)/2-z)])
    out['UEG']=bulk
    for label,d in [('lane',Radial('lane')),('core_halo',Radial('core_halo')),('radial_layers',Radial('layers')),
                    ('droplets',Cubical(12,'droplets')),('layers',Cubical(12,'layers')),('random',Cubical(12,'random')),
                    ('adversarial',Cubical(12,adv)),('jointly_searched',Cubical(12,parameters))]:
        out[label]=ensemble(d)
    print({k:v['minimum_both'] for k,v in out.items() if k!='UEG'},flush=True)
    (OUT/'physical_marks.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
