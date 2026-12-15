"""Unreduced 3D FFT comparison using the complete grid and all cell pairs.

This phase reuses the archived input separations in summary.json. It does
not use the reflection transforms, the angular truncation or the reduced
cell projection. The same corrected lattice singular value is used as in
the cubic sector calculation.
"""
import json
import resource
import time
from itertools import product
import numpy as np
from cartesian import direct_fft
from spectral import ROOT, PS, C1, top, weighted, fields, lane_rho, dot, minimize_price
from hybrid import cost


def solve(n, d, count, eps):
    dx = (2+d)/n
    coord = (np.arange(n)+.5-n/2)*dx
    xyz = np.array(np.meshgrid(coord,coord,coord,indexing='ij')).reshape(3,-1)
    centers = (list(product([-d/2,d/2],repeat=3)) if count==8 else [[0.,0.,-d/2],[0.,0.,d/2]])
    dist = np.array([np.linalg.norm(xyz-np.array(p)[:,None],axis=0) for p in centers])
    label = dist.argmin(axis=0)
    rho = np.zeros_like(dist)
    inside = dist<1
    rho[inside] = lane_rho(dist[inside])
    g,h,raw = fields(rho.sum(axis=0),dx**3,count)
    K = direct_fft(n,dx)
    B = weighted(K,g)
    t,resid = top(B,h,g,tol=3.e-9)
    result = minimize_price(B,g,h,t)
    mass = g*h
    cells = [np.flatnonzero(label==i) for i in range(count)]
    V = np.stack([K(mass*(label==i)) for i in range(count)])
    own = V[label,np.arange(label.size)]
    V[label,np.arange(label.size)] = -np.inf
    M = V.max(axis=0)
    f,row = cost(mass,own,M,dot(h,h),eps)
    edges = []
    for i,ix in enumerate(cells):
        for j,jx in enumerate(cells[:i]):
            a,b = M[ix]-V[j,ix],M[jx]-V[i,jx]
            den = dot(mass[ix],a)
            if den>0:
                edges.append((ix,jx,a,b,den))
    def operator(x):
        y = f*x
        z = K(y)
        for ix,jx,a,b,den in edges:
            z[ix] += a*(dot(b,y[jx])/den)
            z[jx] += b*(dot(a,y[ix])/den)
        return .5*f*z
    denom = np.bincount(label,weights=f*f)
    def project(x):
        return x-f*(np.bincount(label,weights=f*x)/denom)[label]
    val,err = top(lambda x:project(operator(project(x))), f,tol=1.e-8)
    row.update(condition_margin=1-val,max_spectral_residual=err)
    return dict(n=n,d=d,raw_mass=raw,projected_residual=resid,hybrid=row,**result)


def main():
    t0 = time.monotonic()
    path = ROOT/'summary.json'
    data = json.loads(path.read_text())
    print('Unreduced free-space 3D convolution. All cell means projected explicitly.')
    for key,case in data['holdouts'].items():
        count = 8 if key.startswith('droplets_8') else 2
        fine = case['levels'][-1]
        same = case['levels'][0] if count==8 else fine
        eps = fine['hybrid']['floor']
        # Unit-mass inequality gives sum D_i <= C1 I for the exact partition.
        for row in case['levels']:
            hy = row['hybrid']
            hy['conditional_C1_estimate'] = C1+hy['price_clip']+2*hy['extra_contact']
        rows = []
        for n in ([64] if count==8 else [48,64]):
            r = solve(n,case['d'],count,eps)
            rows.append(r)
            print(key,n,'scalar %.10f hybrid %.10f condition margin %.7f'%(
                r['upper'],r['hybrid']['conditional_cost'],r['hybrid']['condition_margin']))
        diff = dict(upper=r['upper']-same['upper'],
                    hybrid=r['hybrid']['conditional_cost']-same['hybrid']['conditional_cost'],
                    margin=r['hybrid']['condition_margin']-same['hybrid']['condition_margin'])
        case['unreduced_3D'] = dict(levels=rows,comparison='same cube grid or finest polar grid',
                                     difference=diff)
        print('difference',diff)
    data['definitions']['conditional_C1_estimate'] = (
        'Use the supplied unit-mass inequality on each partition cell and charge the sampled '
        'price and diagonal corrections. Conditional on PSD, with no continuum enclosure.')
    data['full_grid_elapsed_s'] = time.monotonic()-t0
    data['peak_rss_kib'] = max(data['peak_rss_kib'],resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    path.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
    print('Max RSS over both processes',data['peak_rss_kib'],'KiB. PS',PS)


if __name__=='__main__':
    main()
