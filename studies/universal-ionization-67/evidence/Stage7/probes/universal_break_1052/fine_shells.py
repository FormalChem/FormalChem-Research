"""Degree elevation and further constrained variational relaxation near the crossing."""
from shell_search import HERE,DEG,NR,BASE,entry,optimize,rebuild
from math import comb
import numpy as np
import json

def main():
    obj=json.loads((HERE/'shell_1_axes.json').read_text())['seeds']
    order=64
    # Express the original normalized Bernstein densities in degree 64.
    elev=np.zeros((DEG+1,order+1))
    for i in range(DEG+1):
        for j in range(order-DEG+1):
            elev[i,i+j]=(DEG+1)/(order+1)*comb(DEG,i)*comb(order-DEG,j)/comb(order,i+j)
    pol=rebuild(obj['4.7']['polar'],1)@elev
    rad=rebuild(obj['4.6']['radial'],1)@elev
    out={}
    for s in ['4.67','4.65','4.64','4.63','4.62','4.61','4.6','4.58','4.56','4.55','4.7']:
        v,pol=optimize(float(s),1,pol,maxiter=1800)
        w,rad=optimize(float(s),1,rad,maxiter=500)
        out[s]=dict(polar=dict(search_value=v,counts=entry(pol)),radial=dict(search_value=w,counts=entry(rad)))
        (HERE/'fine_shells.json').write_text(json.dumps(dict(base=str(BASE),degree=order,radii=NR,axes=1,seeds=out),separators=(',',':'))+'\n')
        print(s,v,w,flush=True)
if __name__=='__main__':main()
