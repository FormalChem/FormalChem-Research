"""Independently evaluate the signed shell Gram candidates on a finer spatial mesh."""
import argparse
import numpy as np
from gram_shells import Physical,HERE

def run(tag):
    z=np.load(HERE/(tag+'.npz'))
    d=Physical(float(z['ratio']),int(z['n']),int(z['leak']))
    Q=(z['ray'].T*z['weight'])@z['ray']
    xx=Q[d.left,d.right]
    r=np.unique(np.r_[0,np.geomspace(1e-6,.018,160),np.linspace(.018,2.,1301),np.linspace(2,5.,120)])
    MM=np.concatenate([d.marginal(v)@xx for v in np.array_split(r,50)])
    low=(0.,0,0.)
    for m in range(d.n):
        ids=np.flatnonzero(d.m==m)
        vals=d.spatial(r,ids,d.x)@(xx[ids]*d.x[ids]/d.y[ids]**3)*d.ratio**(2.5*m)
        j=np.argmin(vals)
        if vals[j]<low[0]:low=(vals[j],m,r[j])
    print('candidate',tag,'Full-spectrum homogeneous Gram, minimum ray weight',min(z['weight']),
          'E',d.E@xx,'A',d.A@xx,'Mmax',max(MM),'radius',r[MM.argmax()],
          'minimum_scaled_density',low[0],'theta',d.ratio**low[1],'radius',low[2],flush=True)
    np.savez(HERE/(tag+'_validation.npz'),E=d.E@xx,A=d.A@xx,M=max(MM),min_scaled=low[0],
             theta=d.ratio**low[1],radius=low[2],rM=r[MM.argmax()])

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('tag');run(ap.parse_args().tag)
