"""Exact half-occupation support functions and their multimode corrections."""
import itertools
import json
import warnings
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.optimize import OptimizeWarning,linprog
from scipy.spatial.distance import cdist

from projector_moments import states
from sector_extrema import uniform_weights

OUT=Path(__file__).resolve().parent


def maximum_matching(w):
    n=len(w)
    @lru_cache(None)
    def rec(mask):
        if mask==0:
            return (0.,())
        first=(mask & -mask).bit_length()-1
        rest=mask^(1<<first)
        opts=[rec(rest)]
        for j in range(first+1,n):
            if rest&(1<<j):
                v,edges=rec(rest^(1<<j))
                opts.append((v+w[first,j],edges+((first,j),)))
        return max(opts)
    return rec((1<<n)-1)


def weights_from_shapes(coords,U,k,ueg):
    if ueg:
        v,_=uniform_weights(k,cutoff=64)
        return v[(np.arange(k)[:,None]-np.arange(k))%k]
    # Whole disjoint basis balls, grouped into cells. Scale each reference cell
    # to mass 1/2 while preserving its shape. The resulting weights are exact
    # normalized Coulomb integrals of the reweighted shapes (float evaluation).
    rho=np.sum(abs(U)**2,axis=1)
    groups=np.array_split(np.argsort(coords@np.array([.731,.43,1.7])),k)
    shapes=np.zeros((k,len(rho)))
    for i,ix in enumerate(groups):
        shapes[i,ix]=rho[ix]/rho[ix].sum()
    ds=cdist(coords,coords)
    np.fill_diagonal(ds,5*.2/6)
    return shapes@(1/ds)@shapes.T


def half_effects(coords,U,k):
    # Nonatomic constant-density site balls permit splitting any fraction of
    # a site by a plane. Every piece contributes that fraction of its local effect.
    r=U.shape[1]
    if k>2*r:
        return None
    order=np.argsort(coords@np.array([.731,.43,1.7]))
    effects=np.zeros((k,r,r),complex)
    cm=0.
    for a in order:
        v=U[a]
        mass=float(np.vdot(v,v).real)
        if mass<=0:
            continue
        intervals=np.arange(k)*.5
        overlap=np.maximum(0.,np.minimum(cm+mass,intervals+.5)-np.maximum(cm,intervals))
        effects+=overlap[:,None,None]/mass*np.outer(v.conj(),v)
        cm+=mass
    return effects


def evaluate(w,effects):
    n=len(w)
    ii,jj=np.triu_indices(n,1)
    subsets=[s for l in range(3,n+1,2) for s in itertools.combinations(range(n),l)]
    rows=np.array([((ii==a)|(jj==a)).astype(float) for a in range(n)]
                  +[(np.isin(ii,s)&np.isin(jj,s)).astype(float) for s in subsets])
    rhs=np.array([1.]*n+[len(s)//2 for s in subsets])
    with warnings.catch_warnings():
        warnings.simplefilter('ignore', OptimizeWarning)
        lp=linprog(-w[ii,jj],A_ub=rows,b_ub=rhs,bounds=(0,None),method='highs', options={'threads':1})
    if not lp.success:
        raise ValueError(lp.message)
    v,edges=maximum_matching(w)
    dual=-lp.ineqlin.marginals
    cover=dual@rows
    y=dual[:n]
    z=dual[n:]
    theta=y.copy()
    for s,mult in zip(subsets,z):
        theta[list(s)]+=.5*mult
    res=dict(maximum_matching=v,matching=edges,support_X=np.trace(w)/8+v/4,
             enumeration_vs_LP=abs(v+lp.fun),min_dual_cover_slack=float((cover-w[ii,jj]).min()))
    if effects is not None:
        b=np.einsum('aij,bji->ab',effects,effects).real
        defect=.25-np.diag(b)
        row=1+4*defect-4*(b.sum(axis=1)-b.diagonal())
        odd=[np.floor(len(s)/2)+2*defect[list(s)].sum()-4*np.triu(b[np.ix_(s,s)],1).sum() for s in subsets]
        model=res['support_X']
        cap=model+(theta-.5*np.diag(w))@defect
        measured=.5*(w*b).sum()
        res['true_block_kernel']=dict(max_half_mass_error=float(np.max(abs(np.trace(effects,axis1=1,axis2=2)-.5))),
                                      min_corrected_row_slack=row.min(),
                                      min_corrected_odd_slack=min(odd,default=None),
                                      actual=measured,purity_corrected_upper=cap,
                                      corrected_slack=cap-measured)
    return res


def main():
    output={}
    for name,coords,U,_ in states():
        output[name]={}
        for k in [2,3,4,8]:
            w=weights_from_shapes(coords,U,k,name=='UEG_periodic')
            output[name][str(k)]=evaluate(w,half_effects(coords,U,k))
    w=np.zeros((5,5))
    for i in range(5):
        w[i,(i+1)%5]=w[(i+1)%5,i]=1
    output['five_cycle']=evaluate(w,None)
    output['five_cycle']['rows_triangles_and_Schur_feasible_fractional_objective']=2.5
    polygons={}
    for k in (3,5):
        theta=2*np.pi*np.arange(k)/k
        vertices=np.column_stack((np.cos(theta),np.sin(theta)))/(2*np.sin(np.pi/k))
        ds=cdist(vertices,vertices)
        np.fill_diagonal(ds,5/12)  # touching radius-1/2 balls, w_ii=12/5
        poly=evaluate(1/ds,None)
        I=k*.5**(4/3)/(.5*(4*np.pi/3)**(1/3))
        poly['I']=I
        poly['true_X_over_I']=poly['support_X']/I
        poly['edge_half_fraction_X_over_I']=(k*(12/5)/8+k/8)/I
        polygons[str(k)]=poly
    output['Coulomb_regular_polygons']=polygons
    # Unequal occupancies: complementary nearest neighbors attain the row
    # bound, or (with one unpaired site for k=3) the total spectral bound.
    unequal={}
    for k in [2,3,4,8]:
        centers=np.array([[5*(i//2)+i%2,0.,0.] for i in range(k)])
        d=np.array([.30,.70,.43,.57,.39,.61,.47,.53])[:k]
        dist=cdist(centers,centers)
        np.fill_diagonal(dist,5/12)
        w=1/dist
        X=.5*np.dot(w.diagonal(),d*d)
        pairs=[(i,i+1) for i in range(0,k-1,2)]
        X+=sum(w[i,j]*d[i]*d[j] for i,j in pairs)
        q=d.sum()
        I=np.sum(d**(4/3))/(.5*(4*np.pi/3)**(1/3))
        unequal[str(k)]=dict(diagonal=d.tolist(),pairs=pairs,Q=q,X=X,X_over_I=X/I)
    output['complementary_unequal_neighbor_pairs']=unequal
    (OUT/'matching_extrema.json').write_text(json.dumps(output,indent=2)+'\n')
    for name,vals in output.items():
        if name in ('five_cycle','Coulomb_regular_polygons','complementary_unequal_neighbor_pairs'):
            print(name,vals)
        else:
            print(name,{k:round(v['support_X'],9) for k,v in vals.items()})
if __name__=='__main__':
    main()
