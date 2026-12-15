"""Free-space spinless exchange in a nonorthogonal multi-center Gaussian basis."""
import json
import time
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
from scipy.special import erf
from scipy.spatial.distance import cdist

OUT = Path(__file__).resolve().parent
ALPHAS = np.geomspace(.16, 10, 7)
DIRECTIONS = np.vstack((np.eye(3), -np.eye(3), np.array([[1., 1., 0.], [0., 1., 1.], [1., 0., 1.]])/np.sqrt(2)))


def integration_grid(sites, order):
    nr, nt, np_ = order
    r, wr = leggauss(nr)
    # The rational map integrates to infinity. Each site has a smooth quadrature weight.
    r = (1+r)/(1-r)
    wr *= (1+r)**2/2
    t, wt = leggauss(nt)
    phi = 2*np.pi*(np.arange(np_)+.31)/np_
    ring = np.sqrt(1-t*t)
    sphere = np.stack(np.broadcast_arrays(ring[:, None]*np.cos(phi), ring[:, None]*np.sin(phi), t[:, None]), -1)
    offsets = (r[:, None, None, None]*sphere).reshape(-1,3)
    weight = (wr[:, None, None]*r[:,None,None]**2*wt[None,:,None]*np.ones(np_)*2*np.pi/np_).ravel()
    all_x, all_w = [], []
    for i, center in enumerate(sites):
        x = center + offsets
        distances = cdist(x, sites)
        scaled = (distances.min(axis=1)[:,None]/np.maximum(distances,1e-100))**8
        all_x.append(x)
        all_w.append(weight*scaled[:,i]/scaled.sum(axis=1))
    return np.vstack(all_x), np.concatenate(all_w)


class Basis:
    def __init__(self, sites, angular):
        self.sites = np.array(sites)
        locations, exponents = [], []
        for i, site in enumerate(self.sites):
            locations.extend([site]*len(ALPHAS))
            exponents.extend(ALPHAS)
            if angular:
                dirs = DIRECTIONS if i == 0 else DIRECTIONS[:3]
                for v in dirs:
                    locations.append(site + .64*v)
                    exponents.append(1.35)
        self.loc = np.array(locations)
        self.a = np.array(exponents)
        a = self.a
        self.norm = (2*a/np.pi)**.75
        widths = a[:,None]+a[None,:]
        d2 = cdist(self.loc, self.loc, 'sqeuclidean')
        self.S = np.outer(self.norm,self.norm)*(np.pi/widths)**1.5*np.exp(-np.outer(a,a)/widths*d2)
        s, u = eigh(self.S)
        keep = s > 2e-8
        self.T = u[:,keep]/np.sqrt(s[keep])
        self.to_orth = self.T.T@self.S
        centers = ((a[:,None]*self.loc)[:,None,:]+(a[:,None]*self.loc)[None,:,:])/widths[:,:,None]
        dist = cdist(centers.reshape(-1,3), centers.reshape(-1,3))
        p = widths.ravel()
        eta = np.sqrt(p[:,None]*p[None,:]/(p[:,None]+p[None,:]))
        j = np.divide(erf(dist*eta),dist,out=2*eta/np.sqrt(np.pi),where=dist>1e-12)
        j *= np.outer(self.S.ravel(),self.S.ravel())
        n = len(a)
        self.kmap = np.ascontiguousarray(j.reshape(n,n,n,n).transpose(0,2,1,3)).reshape(n*n,n*n)

    def grid(self,order):
        x,w = integration_grid(self.sites, order)
        vals = self.norm*np.exp(-self.a*cdist(x,self.loc,'sqeuclidean'))
        return np.ascontiguousarray(vals@self.T), w

    def energy(self,C,grid,grad=False):
        v,w = grid
        raw = self.T@C
        p = raw@raw.conj().T
        # The ERI map is real. Separate products avoid complex copies of that map.
        k = (self.kmap@p.real.ravel()).reshape(p.shape)
        if np.iscomplexobj(C):
            k = k + 1j*(self.kmap@p.imag.ravel()).reshape(p.shape)
        X = .5*np.vdot(p,k).real
        orb = v@C
        rho = np.einsum('ij,ij->i',orb.conj(),orb).real
        weights = w*np.cbrt(np.maximum(rho,0))
        I = weights@rho
        ratio = X/I
        if not grad:
            return float(ratio), float(X), float(I), float(w@rho)
        g = (2/I)*(self.T.T@(k@raw)-(4*ratio/3)*(v.T@(weights[:,None]*orb)))
        return ratio, g-C@(C.conj().T@g)

    def local_start(self,n,reference):
        coeff = np.zeros((len(self.a),n))
        for i in range(min(n,len(self.sites))):
            where = np.flatnonzero(np.linalg.norm(self.loc-self.sites[i],axis=1)<1e-10)
            coeff[where,i] = reference
        if n>len(self.sites):
            rng = np.random.default_rng(230+n)
            coeff[:,len(self.sites):] = rng.normal(size=(len(self.a),n-len(self.sites)))
        return np.linalg.qr(self.to_orth@coeff)[0]


def ascent(basis,C,grid,steps):
    step = 1.0
    for it in range(steps):
        value,g = basis.energy(C,grid,True)
        g2 = np.vdot(g,g).real
        if g2 < 1e-14:
            break
        for backtrack in range(22):
            trial = np.linalg.qr(C+step*g)[0]
            if basis.energy(trial,grid)[0] >= value+1e-4*step*g2:
                C = trial
                step = min(step*1.5,25.)
                break
            step *= .5
        else:
            break
    return C,it+1


def one_case(name,sites,n,ref,angular=True):
    b = Basis(sites,angular)
    coarse = b.grid((26,8,13))
    rng = np.random.default_rng(1200+31*n+len(sites))
    starts = [b.local_start(n,ref),np.linalg.qr(rng.normal(size=(b.T.shape[1],n))+1j*rng.normal(size=(b.T.shape[1],n)))[0]]
    candidates = [ascent(b,C,coarse,55)[0] for C in starts]
    medium = b.grid((39,12,23))
    scores = [b.energy(C,medium)[0] for C in candidates]
    C,nit = ascent(b,candidates[np.argmax(scores)],medium,30)
    records = {}
    for order in [(39,12,23),(55,17,32),(76,24,48)]:
        records[str(order)] = b.energy(C,b.grid(order))
    err = float(np.linalg.norm(C.conj().T@C-np.eye(n)))
    return dict(name=name,rank=n,sites=np.asarray(sites).tolist(),dimension=int(b.T.shape[1]),
                medium_start_scores=scores,final_iterations=nit,refinement_ratio_X_I_mass=records,
                orthogonality_error=err),C


def main():
    t0 = time.monotonic()
    b = Basis([[0.,0,0]],False)
    C = np.linalg.qr(b.to_orth[:,[3]])[0]
    grid = b.grid((84,2,3))
    ref,_ = ascent(b,C,grid,950)
    ref = (b.T@ref)[:,0]
    calibration = b.energy(b.to_orth@ref[:,None],b.grid((136,3,5)))
    # Independently check the analytic Coulomb ERIs against a normalized single Gaussian.
    F = b.to_orth[:,[3]]
    _,x,iden,_ = b.energy(F,grid)
    alpha = b.a[3]
    x_exact = np.sqrt(alpha/np.pi)
    i_exact = (2*alpha/np.pi)**2*(3*np.pi/(8*alpha))**1.5
    summary = dict(seed_rule="1200+31*N+ncenters",reference_coefficients=ref.tolist(),
                   rank1_gaussian_basis=calibration,single_gaussian_abs_errors=[abs(x-x_exact),abs(iden-i_exact)],cases=[])
    origin=np.zeros(3)
    geometry=np.array([[0,0,0],[1,0,0],[.38,1.07,.13],[-.21,.36,1.11]])
    def save():
        summary['elapsed_seconds']=time.monotonic()-t0
        (OUT/'orbital_search.json').write_text(json.dumps(summary,indent=2)+'\n')
    save()
    for n in [2,3,4]:
        for label,sites in [('one_center',[origin]),('overlap',geometry[:n]*1.55),('multi_center',geometry[:n]*3.6)]:
            result,C = one_case(label,sites,n,ref)
            summary['cases'].append(result)
            np.save(OUT/f'orbitals_{n}_{label}.npy',C)
            save()
            print(n,label,result['refinement_ratio_X_I_mass'],flush=True)

if __name__ == '__main__':
    main()
