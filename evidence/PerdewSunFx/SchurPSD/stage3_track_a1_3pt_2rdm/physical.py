"""A1-0. Finite volume projections and exact local sign tests.
A matrix acts in normalized indicator modes of equal cubes. Point sampling
discretizes the masks, never the upper operator inequality at a point.
The volume cap is checked separately in physical volume coordinates to
avoid attributing the entire self-cell to the innermost shell.
"""
from itertools import product

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import hadamard
from scipy.spatial.distance import cdist
from scipy.special import spherical_jn

from lift import (SHELLS, SHORT, LONG, block_slack, car, gram_slacks, mark_slack,
                  mark_specs, mineig, shell_index)


def grid(n):
    return np.indices((n,)*3).reshape(3, -1).T.astype(float)


def examples():
    x = grid(4)
    k = np.vstack([np.zeros((1, 3)), np.eye(3), -np.eye(3)])
    yield "UEG_periodic", x, np.exp((2j*np.pi/4)*(x @ k.T))/8, 1., 4

    eps = 1e-6
    lane = solve_ivp(lambda r, v: (v[1], -2*v[1]/r-v[0]**3), (eps, 7),
                     [1-eps**2/6, -eps/3], method="DOP853", dense_output=True,
                     rtol=1.e-12, atol=1.e-14)
    x = grid(6)-2.5
    r = np.linalg.norm(x, axis=1)
    amp = np.maximum(lane.sol(1.45*r)[0], 0)**1.5
    amp /= np.linalg.norm(amp)
    yield "Lane_Emden_n3", x*1.45, amp[:, None], 1.45, None
    data = np.c_[np.exp(-r**2/2), np.exp(-r**2/10), (x[:, 0]+1j*x[:, 1])*np.exp(-r**2/7)]
    yield "core_halo", x, np.linalg.qr(data)[0], 1., None

    small = grid(3)-1
    centers = np.array([[0, 0, 0], [5, 0, 0], [0, 6, 1]])
    a = np.exp(-np.sum(small**2, axis=1))
    U = np.kron(np.eye(3), (a/np.linalg.norm(a))[:, None])
    yield "multi_droplet", np.vstack([small+c for c in centers]), U, 1., None
    for k in (1, 2, 3):
        n = 8**k
        p = (np.eye(n)+hadamard(n)/np.sqrt(n))/2
        _, vectors = np.linalg.eigh(p)
        yield f"Walsh_8^{k}", grid(2**k)/2**k, vectors[:, n//2:], 1/2**k, None
    yield "two_mode", grid(2), np.tile(np.eye(2), (4, 1))/2, 1., None


def geometry(p, r):
    """Pointwise verification dominates every spatial average.
    All 8 assignments and every L cover all windows, including their edges.
    """
    Ls = sorted(set(L for _, _, L in mark_specs()))
    slack = min(float(np.min(mark_slack(a, b, c, p, L)))
                for L in Ls for a, b, c in product([0, 1], repeat=3))
    return dict(mark=slack, D3=float(np.min(1-sum(p)+2*r)),
                jordan=float(min(np.min(v+np.sqrt(v)-2*r) for v in p)),
                signed_min=float(np.min(r)))


def gas():
    """Infinite UEG in kF=1 units on genuine triangular configurations.
    Translation-invariant Hadamard multipliers commute with the projector;
    their P-to-hole sector is zero per unit volume.
    """
    lengths = np.geomspace(.002, 70., 300)
    pairs = np.array([[1., l, k] for l, k in product(SHORT, LONG)])
    rs = (pairs[:, :, None]*lengths).transpose(1, 0, 2)
    g = 3*spherical_jn(1, rs)/rs
    return geometry(g**2, g.prod(0))


def volume_caps(x, dx, p, a, period):
    """In spherical coordinates around x, m_i/cap_i is the average
    of 1_i p_xy (a_y/(a_x high))^3 over a unit-mass shell. Evaluate it
    on actual cube supports; pointwise boundedness controls all quadratures.
    """
    rng = np.random.default_rng(319)
    r = rng.uniform(size=128)
    v = rng.normal(size=(128, 3))
    v /= np.linalg.norm(v, axis=1)[:, None]
    out = []
    for i in np.linspace(0, len(x)-1, min(12, len(x)), dtype=int):
        for edges, low, high in SHELLS:
            for u, w in zip(edges, edges[1:]):
                y = x[i] + v*(np.cbrt(u**3+r*(w**3-u**3))/a[i])[:, None]
                delta = y[:, None, :]-x
                if period:
                    delta -= period*np.round(delta/period)
                nearest = np.max(abs(delta), axis=2)
                j = nearest.argmin(1)
                ratio = a[j]/a[i]
                use = ((nearest.min(1) <= dx/2) & (ratio >= low) & (ratio <= high))
                out.append(np.mean(np.where(use, p[i, j]*(ratio/high)**3, 0.)))
    return float(max(out))


def checks(P, a, dist, sample):
    d = P.diagonal().real
    norm = d@a
    q = abs(P)**2
    V = np.sqrt(d[:, None]*d)
    g = P/V
    p = abs(g)**2
    i, j, k = sample
    ring = (g[i, j]*g[j, k]*g[k, i]).real
    tri = geometry([p[i, j], p[i, k], p[j, k]], ring)
    out = dict(**tri, projection=float(np.max(abs(P@P-P))),
               ring_contraction=float(np.max(abs(((P@P)*P.T).real-q))))
    # At every wave vector the angular Schur kernel is a mean of diagonal
    # unitary congruences of q. Arbitrary profile mixtures (all annuli)
    # are further diagonal congruences. Check q and sampled angular forms.
    out["schur_q"] = mineig(q)
    out["angular_schur"] = min(mineig(q*np.sinc(f*dist/np.pi)) for f in (.1, 2., 37., 500.))
    hh = np.sqrt(a[:, None]*a)
    masks_out = []
    minima = {}
    errors = {}
    block_count = 0
    for setting in SHELLS:
        # x is the column index. No pointwise P<=I_3 constraint.
        mask = shell_index(a[:, None]/a, dist*a, setting)
        B = np.array([(mask == h)*P*np.sqrt(a) for h in range(4)])
        PB = P@B
        PBP = PB@P

        def gram(Y):
            vec = Y.reshape(4, -1)
            return (vec@vec.conj().T).real/norm

        C = gram(PB)
        K = gram(PBP)
        m = np.diag(gram(B))
        cross = np.bincount(mask.ravel(), (hh*q).ravel(), minlength=4)/norm
        slacks = gram_slacks(m, cross, C, K)
        errors["HS"] = max(errors.get("HS", 0.), abs(m.sum()-1))
        errors["ring_row"] = max(errors.get("ring_row", 0.), np.max(abs(C.sum(1)-m)))
        errors["T4"] = max(errors.get("T4", 0.), abs(K.sum()-cross.sum()))
        errors["covariance"] = max(errors.get("covariance", 0.),
                                   np.max(abs(gram(PB-PBP)-(C-K))))
        for h in range(4):
            left = np.trace(B[h].conj().T @ PB[h] @ (np.eye(len(P))-P)).real/norm
            errors["trace"] = max(errors.get("trace", 0.), abs(left-C[h, h]+K[h, h]))
        masks_out.extend([m, cross, C.ravel(), K.ravel()])
        # Exact signed ring and local determinant evaluation at each anchor.
        integrated_D = np.zeros((3, 3))
        eliminated = np.zeros(3)
        for z in range(len(P)):
            chi = np.array([mask[:, z] == h for h in range(3)], float)
            u = chi*P[:, z]/np.sqrt(d[z])
            comp = (u.conj() @ (P@u.T))
            l = np.sum(abs(u)**2, axis=1)
            masses = chi@d
            block = chi@q@chi.T
            D = (np.outer(masses, masses)-np.outer(l, masses)
                 -np.outer(masses, l)-block+2*comp.real)
            weight = a[z]*d[z]/norm
            integrated_D += weight*D
            eliminated += weight*(masses*masses-2*l*masses-np.diag(block)+2*l)
            slacks["D_local"] = min(slacks.get("D_local", 1.), float(D.min()))
            val = block_slack(masses, block)
            if val is not None:
                block_count += 1
                slacks["corrected"] = min(slacks.get("corrected", 1.), val)
            slacks["compression"] = min(slacks.get("compression", 1.), mineig(comp),
                                         mineig(np.eye(3)-comp))
            for key, val in car(comp).items():
                slacks[key] = min(slacks.get(key, 1.), val)
        masks_out.append(integrated_D.ravel())
        lhs = np.diag(integrated_D)+2*(C.sum(1)-np.diag(C))[:3]
        errors["lambda_elimination"] = max(errors.get("lambda_elimination", 0.),
                                           np.max(abs(lhs-eliminated)))
        slacks["lambda_combination"] = float(min(eliminated))
        for key, val in slacks.items():
            minima[key] = min(minima.get(key, 1.), val)
    out.update(minima)
    out.update({key+"_error": float(val) for key, val in errors.items()})
    out["block_count"] = block_count
    out["max_normalized_T3"] = float(max(max(z) for z in masks_out[2::5]))
    return out, np.concatenate(masks_out), p


def regression():
    results = {"UEG_infinite_local": gas()}
    assert min(v for k, v in results["UEG_infinite_local"].items() if k != "signed_min") >= -2.e-12
    rng = np.random.default_rng(213)
    for name, x, U, dx, period in examples():
        P = U @ U.conj().T
        a = np.cbrt(P.diagonal().real)/dx
        dist = cdist(x, x)
        ix = rng.integers(len(x), size=(3, 20000))
        r, ref, p = checks(P, a, dist, ix)
        r["max_shell_cap_ratio_sampled"] = volume_caps(x, dx, p, a, period)
        if name == "two_mode":
            F = np.zeros((3, 8))
            for i in range(3):
                F[i, 2*i:2*i+2] = 1
            d, b = F@P.diagonal(), F@abs(P)**2@F.T
            r["cross"] = float(np.triu(b, 1).sum())
            r["uncorrected_rhs"] = float(np.prod(d)+np.prod(1-d))
            r["corrected_margin"] = block_slack(d, b)
            assert (r["cross"], r["uncorrected_rhs"], r["corrected_margin"]) == (.375, .25, .0625)
        # The same density and masks must be used on the entire gauge orbit,
        # including points exactly on a density window boundary.
        phase = np.exp(1j*307.25*np.sum((x+.071)**2, axis=1))
        alt, measured, _ = checks(phase[:, None]*P*phase.conj(), a, dist, ix)
        r["chirp_error"] = max(float(np.max(abs(ref-measured))),
                               max(abs(alt[k]-r[k]) for k in alt if k not in ("block_count", "corrected")))
        for table in (r, alt):
            for k, v in table.items():
                if k.endswith("error") or k in ("projection", "ring_contraction"):
                    assert abs(v) < 2e-9, (name, k, v)
                elif k != "signed_min":
                    assert v >= -2e-9, (name, k, v)
        assert r["max_normalized_T3"] <= 1+2e-9
        assert r["max_shell_cap_ratio_sampled"] <= 1+2e-9
        results[name] = r
        print("physical", name, "min_D", r["D3"], "min_ring", r["signed_min"],
              "chirp", r["chirp_error"], "max_T3", r["max_normalized_T3"], flush=True)
    assert results["Walsh_8^3"]["signed_min"] < 0
    return results

