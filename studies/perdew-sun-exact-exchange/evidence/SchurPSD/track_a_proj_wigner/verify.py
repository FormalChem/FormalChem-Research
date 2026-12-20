"""Reproduce Track A. Run with the thread and memory limits given in RESULT.txt."""
import argparse
from fractions import Fraction
from math import isclose
import os
import resource
import json
from pathlib import Path

available = sorted(os.sched_getaffinity(0))
os.sched_setaffinity(0, available[:2])
limit = 12 * 1024**3
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
resource.setrlimit(resource.RLIMIT_AS, (min(x for x in (limit, soft, hard) if x >= 0), hard))

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import roots_genlaguerre
from continuum import (PI, hierarchy_constants, lane_solution, obstructions, radial_examples,
                       rule, ueg, overlap_bounds, continuous_husimi, wigner_momentum_exchange)


def squared(A):
    return np.vdot(A, A).real


def maximum(A):
    return float(np.max(abs(A)))


def f(t):
    return np.floor(t)+(t-np.floor(t))**2


def factor_tree(q, layers, last_proportional):
    root = np.diag(np.minimum(1., np.maximum(0., q-np.arange(int(np.ceil(q))))))
    fourier = np.exp(2j*PI*np.outer(np.arange(8), np.arange(8))/8)/np.sqrt(8)
    level = [root]
    rows = []
    sum_residual = 0.
    for depth in range(layers):
        children = []
        cross = 0.
        for parent in level:
            if last_proportional and depth == layers-1:
                family = [parent/8]*8
            else:
                t = q/(8**(depth+1))
                full = int(np.floor(t))
                vals, vec = np.linalg.eigh(parent)
                order = np.argsort(-vals)
                vals, vec = vals[order], vec[:, order]
                keep = np.flatnonzero(vals[8*full:] > 3e-13) + 8*full
                R = (vec[:, keep]*np.sqrt(vals[keep])) @ fourier[:len(keep)]
                family = []
                for i in range(8):
                    E = vec[:, i*full:(i+1)*full]
                    family.append(E@E.conj().T + np.outer(R[:,i], R[:,i].conj()))
            sum_residual = max(sum_residual, maximum(sum(family)-parent))
            cross += squared(parent)-sum(squared(a) for a in family)
            children.extend(family)
        rows.append(dict(depth=depth, parent_square_sum=sum(squared(a) for a in level),
                         cross_sum=cross, min_child_eig=min(np.linalg.eigvalsh(a)[0] for a in children),
                         leaf_mass_error=max(abs(np.trace(a).real-q/8**(depth+1)) for a in children)))
        level = children
    observed = sum(2**i*r["cross_sum"] for i,r in enumerate(rows))
    exact = 0.
    for i in range(layers):
        s = 8**i*f(q/8**i)
        if last_proportional and i == layers-1:
            child = s/8
        else:
            child = 8**(i+1)*f(q/8**(i+1))
        exact += 2**i*(s-child)
    return dict(rows=rows, child_sum_max_error=sum_residual, physical_value=observed,
                predicted_value=exact, error=abs(observed-exact))


class Torus:
    def __init__(self,n):
        self.n = n
        self.shape = (n,)*3
        self.size = n**3
        self.idx = np.indices(self.shape).reshape(3,-1).T
        self.coords = self.idx - n//2
        def flat(points):
            return np.ravel_multi_index((points % n).transpose(2,0,1), self.shape)
        plus = self.idx[:,None]+((n+1)//2)*self.idx[None,:]
        minus = self.idx[:,None]-((n+1)//2)*self.idx[None,:]
        self.plus, self.minus = flat(plus), flat(minus)
        self.diff = flat(self.idx[:,None]-self.idx[None,:])
        d = np.linalg.norm((self.idx+n//2)%n-n//2,axis=1)
        self.kernel = 1/np.where(d>0,d,1.)
        self.kernel[0] = 1.8
        self.J = self.kernel[self.diff]
        g = np.exp(-d*d/(2*1.2**2))
        self.g = g/np.linalg.norm(g)
        self.gq = self.g[self.diff]

    def transforms(self, a, inverse=False):
        fun = np.fft.ifftn if inverse else np.fft.fftn
        return fun(a.reshape(-1,*self.shape), axes=(1,2,3)).reshape(-1,self.size)

    def symbols(self, U, P):
        W = self.transforms(P[self.plus,self.minus])
        H = np.zeros_like(W.real)
        for orbital in U.T:
            H += abs(self.transforms(self.gq*orbital[None,:]))**2
        return W,H

    def exchange_symbol(self, A):
        # Circular convolution of the actual Fourier multiplier with A in p.
        KA = self.transforms(self.transforms(A, inverse=True)*self.kernel)
        return np.vdot(A, KA).real/(2*self.size)

    def moments(self, U):
        levels = []
        for m in [1,2,4]:
            index = self.idx*m//self.n
            keys = (index[:,0]*m+index[:,1])*m+index[:,2]
            group = []
            for k in range(m**3):
                v = U[keys==k]
                group.append(v.conj().T @ v)
            levels.append(np.array(group))
        parent_err = 0.
        for i,m in enumerate([1,2]):
            for parent, a in enumerate(levels[i]):
                idx = np.array(np.unravel_index(parent, (m,)*3))
                kids = 2*idx+np.indices((2,)*3).reshape(3,-1).T
                sub = np.ravel_multi_index(kids.T, (2*m,)*3)
                parent_err=max(parent_err,maximum(a-np.sum(levels[i+1][sub],axis=0)))
        a,b,c=levels[1],levels[2],levels[1]
        tri=np.einsum('iab,jbc,kca->ijk',a,b,c,optimize=True)
        cyclic=np.einsum('jab,kbc,ica->ijk',b,c,a,optimize=True)
        contraction=np.einsum('iab,kba->ik',a,c,optimize=True)
        pair_rows=[]
        # Finite-box masks need not have equal masses or the continuum overlap fraction.
        A=np.linalg.norm(self.coords,axis=1)<=2.
        for radius,center in [(2.,[1,0,0]),(4.,[3,0,0])]:
            B=np.linalg.norm(self.coords-center,axis=1)<=radius
            def effect(mask):
                u=U[mask]
                return u.conj().T@u
            C,L,R=map(effect,[A&B,A&~B,B&~A])
            masses=[np.trace(s).real for s in (C,L,R)]
            m,l,r=masses
            actual=squared(C+L)+squared(C+R)
            upper=min(f(m+l)+f(m+r),2*m+f(l)+f(r))
            pair_rows.append(dict(masses=masses, actual=actual, upper=upper, slack=upper-actual))
        return dict(parent=parent_err, cyclic=maximum(tri-cyclic), overlapping=pair_rows,
                    marginal=maximum(tri.sum(axis=1)-contraction),
                    cross=[sum(squared(v) for v in levels[i])-sum(squared(v) for v in levels[i+1])
                           for i in range(2)])

    def invariants(self, U):
        P=U@U.conj().T
        rho = np.diag(P).real
        PP = P@P
        X=.5*np.sum(self.J*abs(P)**2)
        # Three contractions of the symmetric representation have the same trace by relabeling.
        delta_sum = P*PP.T
        X3=.5*np.sum(self.J*delta_sum)
        probes={}
        phase=np.exp(.31j*self.coords[:,1,None] + .07j*self.coords[None,:,2]**2)
        for label, w in [('radial',np.sqrt(self.J)), ('complex',np.sqrt(self.J)*phase)]:
            B=w*P
            left=U.conj().T@B
            block=left@U
            T3,T4=squared(left),squared(block)
            D=squared(left-block@U.conj().T)
            direct3=np.trace(B.conj().T@(P@B))
            direct4=np.trace((B.conj().T@P)@(B@P))
            probes[label]=dict(T3=T3,T4=T4,D=D,expanded_residual=max(abs(direct3-T3),abs(direct4-T4),abs(T3-T4-D)))
        W,H=self.symbols(U,P)
        XW=self.exchange_symbol(W)
        XH=self.exchange_symbol(H)
        kinv=self.transforms(W,inverse=True)
        recovered=np.empty_like(P,dtype=complex)
        recovered[self.plus,self.minus]=kinv
        star=self.transforms((recovered@recovered)[self.plus,self.minus])
        dH=H.sum(axis=1)/self.size
        Wm=(W.sum(axis=1)/self.size).real
        groups=self.moments(U)
        rng=np.random.default_rng(1208)
        gram_min={}
        spectator={}
        for size in [3,4]:
            ix=np.array([rng.choice(self.size,size,replace=False) for _ in range(100)])
            small=P[ix[:,:,None],ix[:,None,:]]
            gram_min[str(size)]=min(np.linalg.eigvalsh(small).min(),
                                    np.linalg.eigvalsh(np.eye(size)-small).min())
            base_indices=ix[:12,:-1]
            lifted=np.concatenate((np.broadcast_to(base_indices[:,None,:],(12,self.size,size-1)),
                                   np.broadcast_to(np.arange(self.size)[None,:,None],(12,self.size,1))),axis=2)
            reduced=np.linalg.det(P[base_indices[:,:,None],base_indices[:,None,:]])
            integrated=np.linalg.det(P[lifted[:,:,:,None],lifted[:,:,None,:]]).sum(axis=1)
            spectator[str(size)]=maximum(integrated-(U.shape[1]-size+1)*reduced)
        absP=abs(P)
        return dict(X=X, I=np.sum(rho**(4/3)), X3=X3.real, XW=XW, XH=XH,
                    X_modulus=.5*np.sum(self.J*absP*(absP@absP).T),
                    idempotency=maximum(PP-P), signed_marginal=maximum(delta_sum-abs(P)**2),
                    X3_error=abs(X-X3), probes=probes, moments=groups,gram_min=gram_min,
                    determinant_marginal=spectator,
                    W_min=W.real.min(),W_max=W.real.max(),H_min=H.min(),H_max=H.max(),
                    W_real_error=maximum(W.imag),W_inverse=maximum(recovered-P),
                    W_star=maximum(star-W),W_purity=abs(squared(W)/self.size-len(U.T)),
                    W_density=maximum(Wm-rho),H_density=maximum(dH-self.gq**2@rho),
                    H_trace=abs(np.sum(dH)-len(U.T)),W_energy=abs(XW-X)),W,H

    def verify_model(self, U):
        base,W,H=self.invariants(U)
        rows={}
        boost=np.exp(2j*PI*self.idx[:,0]/self.n)
        local=np.exp(1j*(.53*self.coords[:,1]**2+.31*self.coords[:,0]*self.coords[:,2]))
        for name, phase in [('reciprocal_boost',boost),('nonlinear_gauge',local)]:
            state, Wt, Ht=self.invariants(U*phase[:,None])
            row={k:abs(state[k]-base[k]) for k in ['X','I','X3','XW','X_modulus']}
            row['moment_cross']=maximum(np.array(state['moments']['cross'])-base['moments']['cross'])
            row['probe_terms']=max(abs(state['probes'][probe][k]-data[k]) for probe,data in base['probes'].items()
                                   for k in ['T3','T4','D'])
            row['XH_change']=state['XH']-base['XH']
            if name=='reciprocal_boost':
                for key,first,last in [('W_shift',W,Wt),('H_shift',H,Ht)]:
                    shifted=np.roll(first.reshape(-1,*self.shape),1,axis=1).reshape(-1,self.size)
                    row[key]=maximum(shifted-last)
            rows[name]=row
        return dict(base=base, gauge=rows)


def torus_models(T, theta):
    x=T.coords
    modes=[[0,0,0],[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]]
    U=np.exp(2j*PI*T.idx@np.array(modes).T/T.n)/np.sqrt(T.size)
    def packet(center, radius):
        r=np.linalg.norm(x-center,axis=1)/radius
        out=np.zeros_like(r)
        out[r<1]=theta(r[r<1])**1.5
        return out/np.linalg.norm(out)
    def ortho(A):
        return np.linalg.qr(A)[0]
    v=packet([0,0,0],3.25)
    two=np.column_stack([packet([i,0,0],1.8) for i in [-2,2]])
    halo=(x[:,1]+.25j*x[:,2])*np.exp(-np.sum(x*x,axis=1)/10.)
    rng=np.random.default_rng(20261212)
    a=rng.normal(size=(T.size,4))+1j*rng.normal(size=(T.size,4))
    return dict(UEG_periodic=U,Lane_sample=v[:,None],two_drops=two,
                core_halo=ortho(np.column_stack([v,halo])),random_3D=ortho(a))


def momentum_probe(T, U):
    plane=np.exp(2j*PI*T.idx@T.idx.T/T.n)/np.sqrt(T.size)
    occupied=np.sum(abs(plane.conj().T@U)**2,axis=1)>.5
    P=U@U.conj().T
    phase=np.exp(.31j*T.coords[:,1,None]+.07j*T.coords[None,:,2]**2)
    result={}
    for name,w in [('radial',np.sqrt(T.J)),('complex',np.sqrt(T.J)*phase)]:
        matrix=plane.conj().T@(w*P)@plane
        probe=plane.conj().T@w@plane
        expected=np.zeros_like(matrix)
        for s in T.idx[occupied]:
            ix=np.ravel_multi_index(((T.idx-s)%T.n).T,T.shape)
            expected+=probe[np.ix_(ix,ix)]/T.size
        result[name]=dict(block_D=squared(matrix[np.ix_(occupied,~occupied)]),
                          convolution_error=maximum(expected-matrix))
    return result


def gaussian():
    ans={}
    for beta in [0.,1.,10.,100.,1000.]:
        def ratio(logt):
            t=np.exp(logt)
            return t/(1+t)**2.5/(1+(beta*t/(1+t))**2)
        opt=minimize_scalar(lambda s:-ratio(s),bounds=(-24.,12.),method='bounded')
        t=np.exp(opt.x)
        # Independent direct Gaussian coherent overlap H=A exp(-q²/a_H²-p_H²(p-kq)²)
        # Fourier transform in p, square and integrate midpoint and separation radially.
        a=1.
        sigma=np.sqrt(t)
        den=(1/a**2+1/sigma**2)**2+beta**2
        momentum_width=(1/a**2+1/sigma**2)/den
        _,w=roots_genlaguerre(18,.5)
        rho2_integral=np.sum(w*2*PI*((1+t)/2)**1.5*(PI*(1+t))**-3)
        # Laguerre quadrature for r dr with u=r²/(2*momentum_width).
        x0,w0=rule(52,0,40)
        XH=2*PI*rho2_integral*momentum_width*np.sum(w0*np.exp(-x0))
        obs=XH*np.sqrt(2*PI)*a
        ans[str(beta)]=dict(best_t=t, explicitly_integrated=obs, formula=ratio(opt.x),
                            error=abs(obs-ratio(opt.x)), ratio_upper=None if beta==0 else .5/beta)
    return ans


def signed_examples():
    # Walsh matrices on continuum equal-volume indicator functions, sampled exactly.
    from scipy.linalg import hadamard
    result={}
    for m in (8,64,512):
        P=(np.eye(m)+hadamard(m)/np.sqrt(m))/2
        abs_off=abs(P)-np.diag(np.diag(P))
        triple=np.sum(abs_off*(abs_off@abs_off).T)
        expected=(m*(m-1)*(m-2))/(8*m**1.5)
        result[str(m)]=dict(relative_triple_error=abs(triple/expected-1),
                            idempotency=maximum(P@P-P),full_distinct_absolute_mass=triple)
    v=np.array([1.,0.])
    u=np.array([1.,1.])/np.sqrt(2)
    A,B=np.outer(v,v)/2,np.outer(u,u)/2
    result['Jordan']=dict(min_jordan=np.linalg.eigvalsh(A@B+B@A)[0],
                          min_complement=np.linalg.eigvalsh(np.eye(2)-A-B)[0])
    return result


def check_headlines(data, reference=None):
    def require(ok, message):
        if not ok:
            raise AssertionError(message)

    def metric(*keys):
        value = data
        saved = reference
        for key in keys:
            value = value[key]
            if reference is not None:
                saved = saved[key]
        if reference is not None:
            if isinstance(value, str) or value is None:
                matches = value == saved
            else:
                matches = isclose(value, saved, rel_tol=1e-11, abs_tol=1e-12)
            require(matches, f"{'.'.join(keys)}: computed {value!r}, verification.json has {saved!r}")
        return value

    for key in ('T3_over_2X', 'T4_over_2X'):
        value = metric('UEG', key)
        require(abs(value - 8/9) < 1e-11, f'UEG {key} = {value}, expected 8/9')
    require(abs(metric('UEG', 'D')) < 1e-12, 'UEG D must vanish')

    for key, expected in [('moment_integral', 4.38012111758), ('kappa_cube', 0.44831680769),
                          ('ball', 1.5690488887), ('cube', 1.6283578348)]:
        require(abs(metric('constants', key) - expected) < 1e-10, f'wrong {key}')
    cube = data['constants']['cube']
    for depth in (1, 2, 3, 10):
        coupled = metric('constants', 'octree_coupled', str(depth))
        require(coupled == cube * (1 + 3/(4*depth)), f'wrong coupled octree at L={depth}')

    ion_floor = 0.9 * (4*PI/3)**(1/3)
    for b, ceiling in [('1', '1.53725'), ('2', '1.56581')]:
        rounded = Fraction(str(metric('overlapping_balls', b, 'certified_upper_decimal')))
        gain = Fraction(metric('overlapping_balls', b, 'certified_gain_rational'))
        upper = metric('overlapping_balls', b, 'upper_from_rational_gain')
        floor = metric('overlapping_balls', b, 'exact_method_floor')
        require(gain > 0 and ion_floor <= upper <= rounded <= Fraction(ceiling),
                f'overlapping balls b={b}: invalid rational upper bound')
        require(abs(floor - ion_floor) < 1e-12, f'overlapping balls b={b}: wrong method floor')

    for model in ('Lane', 'two_drops'):
        for order in ('28', '52'):
            ratio = metric('continuum', model, order, 'X_over_I')
            require(abs(ratio - 1.0918171857861902) < 1e-11, f'{model} X/I differs from C_1')

    for k in (1, 3, 6, 9, 12, 15):
        size = 8**k
        lower = metric('obstructions', 'Walsh_lower_Xabs_over_I', str(k))
        # Divide out M^(1/6) and compare the remaining finite-size factors.
        scaled = 2**(4/3) / (16 * np.sqrt(3))
        scaled *= (1 - 1/size)*(1 - 2/size) / (1 + 1/np.sqrt(size))**(4/3)
        require(abs(lower / size**(1/6) - scaled) < 1e-12, f'wrong Walsh growth at k={k}')

    for beta in (0., 1., 10., 100., 1000.):
        key = str(beta)
        integrated = metric('gaussian', key, 'explicitly_integrated')
        formula = metric('gaussian', key, 'formula')
        bound = metric('gaussian', key, 'ratio_upper')
        require(integrated > 0 and abs(integrated - formula) < 1e-12,
                f'Gaussian Husimi ratio disagrees with the integral at beta={beta}')
        if beta:
            require(bound == 1/(2*abs(beta)) and 0 < formula <= bound and integrated <= bound,
                    f'Gaussian Husimi chirp bound failed at beta={beta}')
        else:
            require(bound is None, 'unexpected chirp bound at beta=0')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--check', action='store_true', help='compare headline values with verification.json (default)')
    mode.add_argument('--output', type=Path, help='write verified results to this path')
    args = parser.parse_args()
    theta=lane_solution()
    T=Torus(7)
    models=torus_models(T,theta)
    finite={k:T.verify_model(v) for k,v in models.items()}
    constants=hierarchy_constants()
    data=dict(constants=constants, overlapping_balls=overlap_bounds(), UEG=ueg(), continuum=radial_examples(theta),
              tree={f"{q}_{depth}_{last}":factor_tree(q,depth,last)
                    for q,depth in [(1.,2),(5.75,3),(18.375,2)] for last in (False,True)},
              torus_n=T.n, torus=finite, gaussian=gaussian(), obstructions=obstructions(theta),
              signed_examples=signed_examples(), continuum_H=continuous_husimi(theta),
              continuum_Wigner_X=wigner_momentum_exchange(theta),
              UEG_momentum_probe=momentum_probe(T,models['UEG_periodic']))
    # Reporting tolerances measure round-off in identities, not any condition on the conjecture.
    errors=[]
    for label,item in data['UEG_momentum_probe'].items():
        errors.extend([item['convolution_error'],
                       abs(item['block_D']-finite['UEG_periodic']['base']['probes'][label]['D'])])
    for r in finite.values():
        a=r['base']
        errors.extend(a[k] for k in ['idempotency','signed_marginal','X3_error','W_real_error','W_inverse',
                                      'W_star','W_purity','W_density','H_density','H_trace','W_energy'])
        errors.extend(a['moments'][k] for k in ['parent','cyclic','marginal'])
        errors.extend(s['expanded_residual'] for s in a['probes'].values())
        errors.append(max(0.,-a['H_min'],a['H_max']-1.,a['XH']-a['X']))
        errors.extend(max(0.,-p['slack']) for p in a['moments']['overlapping'])
        errors.extend(max(0.,-v) for v in a['gram_min'].values())
        errors.extend(a['determinant_marginal'].values())
        for g in r['gauge'].values():
            errors.extend(v for k,v in g.items() if k!='XH_change')
        errors.append(abs(r['gauge']['reciprocal_boost']['XH_change']))
    data['max_torus_residual']=max(errors)
    data['maximum_tree_residual']=max(max(v['child_sum_max_error'],v['error']) for v in data['tree'].values())
    if not max(errors)<1e-9 or not data['maximum_tree_residual']<1e-9:
        raise ArithmeticError((max(errors),data['maximum_tree_residual']))
    if args.output is None:
        baseline = Path(__file__).with_name('verification.json')
        check_headlines(data, json.loads(baseline.read_text()))
        print('PASS: headline assertions and comparison with verification.json')
    else:
        check_headlines(data)
        args.output.write_text(json.dumps(data, indent=2, allow_nan=False)+'\n')
    print('constants',json.dumps(constants))
    print("overlapping pairs", json.dumps(data["overlapping_balls"]))
    print('UEG',json.dumps(data['UEG']))
    for name,rows in data['continuum'].items():
        row=rows['52']
        print(name,'X/I, T3, T4, D',*(f'{row[k]:.11g}' for k in ('X_over_I','T3','T4','D')))
    for name,rows in finite.items():
        a=rows['base']
        print(name,'torus X, XH, D',*(f'{v:.9g}' for v in [a['X'],a['XH'],a['probes']['radial']['D']]))
    print('max torus residual', data['max_torus_residual'],'max tree residual',data['maximum_tree_residual'])
    print('max Gaussian integral mismatch',max(v['error'] for v in data['gaussian'].values()))


if __name__=='__main__':
    main()
