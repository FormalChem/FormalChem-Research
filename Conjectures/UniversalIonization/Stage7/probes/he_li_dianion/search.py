"""Finite-cut exchange optimization. All floating-point margins are diagnostic."""
import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import time
import warnings

import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import minimize, minimize_scalar, linprog, OptimizeWarning

CASES = {"he4": (2, 4, -2.903), "he3": (2, 3, -2.903), "li5": (3, 5, -7.47)}
KNOTS = np.array([0, .12, .27, .43, .62, .85, 1.12, 1.45, 1.85, 2.35,
                  3, 4, 5.5, 8, 12, 20, 40, 80, 160], dtype=float)
D = tuple(Fraction(val) for val in ("0", "0", "0.5", "1.73205", "3.674234", "6.324555"))
assert all(D[i]**2 <= Fraction(math.comb(i, 2)**2 * (i - 1), 2*i)
           for i in range(2, len(D)))
PI_UPPER = Fraction(355, 113)


def outward_gap(Z, N, upper, j, b):
    def region(k, R, c):
        n = N-k
        charge = Z-k*R/(R+c)
        def dual(h):
            return ((charge*h-np.interp(h, np.arange(n+1), D_FLOAT[:n+1]))/R
                    - n/2*(h/(R*(n-h)))**2)
        proposal = minimize_scalar(lambda h: -dual(h), bounds=(0, n-1e-8),
                                   method="bounded")
        h = max([proposal.x, *range(n)], key=dual)
        lam, sig = h/(R*(n-h)), n/(n-h)
        cost = k*Z**2/2+n*(lam**2/2+lam*(sig-1)**2/R)
        cost += max((charge-lam*sig**2)*i-D_FLOAT[i] for i in range(n+1))/R
        return cost, lam, sig

    def trial(a):
        return max(region(k, b if k == j-1 else a, b)[0] for k in range(j))

    if j == 1:
        a = 0
    else:
        def cost(a):
            return trial(a) + math.pi**2/(8*(b-a)**2)
        a = minimize_scalar(cost, bounds=(b*.02, b*.98), method="bounded").x

    def rat(value):
        return Fraction(round(float(value)*10**7), 10**7)

    aq, bq = rat(a), rat(b)
    rows = []
    for k in range(j):
        R = bq if k == j-1 else aq
        _, lam, sig = region(k, float(R), b)
        lam, sig = rat(lam), rat(sig)
        charge = Z-lam*sig**2-k*R/(R+bq)
        n = N-k
        cost = Fraction(k*Z**2, 2)+n*(lam**2/2+lam*(sig-1)**2/R)
        cost += max(charge*i-D[i] for i in range(n+1))/R
        rows.append((lam, sig, cost))
    ims = PI_UPPER**2/(8*(bq-aq)**2) if j == 2 else Fraction(0)
    bound = -Fraction(str(upper))-max(row[2] for row in rows)-ims
    gap = Fraction(math.floor(bound*10**6), 10**6)
    return dict(j=j, b=str(bq), a=str(aq), d=str(gap), ims=str(ims),
                regional=[[str(value) for value in row] for row in rows])


D_FLOAT = np.array(D, dtype=float)


def gap_choices(Z, N, upper, order):
    points = ([.25,.35,.45,.6,.75,.9,1,1.15,1.35,1.6,1.85,2.1,2.5,3,4,5]
              if order == 1 else
              [.75,.9,1,1.15,1.3,1.45,1.65,1.85,1.94,2.00,2.05,2.10,2.15,2.2,2.3,2.6,3,3.4,3.8,4.5,5,6,7,9])
    result = [outward_gap(Z, N, upper, order, node) for node in points]
    return [row for row in result if float(Fraction(row["d"])) > .025]


def hats(r):
    right = np.clip(np.searchsorted(KNOTS, r, side="right"), 1, len(KNOTS)-1)
    left = right-1
    fraction = np.clip((r-KNOTS[left])/(KNOTS[right]-KNOTS[left]), 0, 1)
    result = np.zeros((len(r), len(KNOTS)))
    result[np.arange(len(r)), left] = 1-fraction
    result[np.arange(len(r)), right] = fraction
    return result, left, right


def radial(v, Z, N, theta, n=750, rmax=800):
    edges = .35*np.sinh(np.linspace(0, np.arcsinh(rmax/.35), n+2))
    dr = np.diff(edges)
    r, mid = edges[1:-1], (edges[1:]+edges[:-1])/2
    mass = (dr[:-1]+dr[1:])/2
    field = hats(r)[0]
    beta, alpha = v[:2]
    kinetic = (mid**2+alpha*mid+beta)/dr
    off = -.5*kinetic[1:-1]/np.sqrt(mass[1:]*mass[:-1])
    diag = .5*(kinetic[1:]+kinetic[:-1])/mass-.5-Z*beta/r+field@v[2:2+len(KNOTS)]
    levels = []
    for ell, count in [(0, 3), (1, 1)]:
        ang = (1-theta)*ell*(ell+1)/2
        vals, vectors = eigh_tridiagonal(diag+ang*(1+alpha/r+beta/r**2),
                                       off, select="i", select_range=(0, count-1),
                                       lapack_driver="stebz")
        for k, (e, y) in enumerate(zip(vals, vectors.T)):
            kinetic_grad = np.diff(np.r_[0, y/np.sqrt(mass), 0])**2/(2*dr)
            rho = y*y
            grad = np.r_[sum(kinetic_grad)+rho@(-Z/r+ang/r**2),
                         mid@kinetic_grad+rho@(ang/r), rho@field,
                         np.zeros(len(v)-2-len(KNOTS))]
            levels.append((e, grad, ell, k))
    occupied = sorted([level for level in levels for _ in range(2*(2*level[2]+1))],
                      key=lambda item: item[0])[:N]
    return (sum(item[0] for item in occupied), np.sum([item[1] for item in occupied], axis=0),
            [(ell, k, float(e)) for e, _, ell, k in levels],
            [(ell, k) for _, _, ell, k in occupied])


class Geometry:
    def __init__(self, Z, N, mode, theta, gram=False, screen_tail="free", collective=False, ramp=0., angular_dim=3):
        self.Z, self.N, self.mode, self.theta, self.gram = Z, N, mode, theta, gram
        self.i, self.j = np.triu_indices(N, 1)
        self.screen_tail = screen_tail
        self.collective, self.ramp = collective, ramp
        self.angular_dim = angular_dim

    def features(self, x):
        return self.evaluate(x, None)

    def evaluate(self, x, v, gap_values=None):
        N, Z = self.N, self.Z
        i, j = self.i, self.j
        r = np.exp(x[:N])
        a, b = r[i], r[j]
        R = a+b
        A = a*a+b*b
        outer = self.mode == "split" and (N == 4 or N == 5)
        theta = self.theta
        gram = self.gram
        if outer:
            rank = np.argsort(np.argsort(r))
            outer_pair = (rank[i] >= N-3)&(rank[j] >= N-3)
            i0, j0 = i[~outer_pair], j[~outer_pair]
            outer_ids = np.where(rank >= N-3)[0]
            inv = 1/R
            homogeneous = np.sum(A[~outer_pair]*inv[~outer_pair])+2/np.sqrt(3)*r[outer_ids].sum()
            if self.screen_tail == "triangle":
                beta = inv.sum()
            else:
                triangle = inv[outer_pair].sum()
                collective = 3/np.linalg.norm(r[outer_ids])
                beta = inv[~outer_pair].sum()+max(triangle, collective)
            linear = len(i)
            angular = 0
        else:
            w = x[N:].reshape(N,self.angular_dim)
            norm = np.linalg.norm(w, axis=1)
            if np.any(norm < 1e-12):
                if v is None:
                    raise ValueError("Zero direction in seed")
                return 1e15, np.zeros_like(x)
            u = w/norm[:, None]
            z = np.clip(np.sum(u[i]*u[j], axis=1), -1, 1)
            d = np.sqrt(np.maximum(1e-24, (a-b)**2+2*a*b*(1-z)))
            inv = 1/d
            homogeneous = A@inv
            beta = inv.sum()
            linear = R@inv
            angular = np.zeros(N)
            if theta and gram:
                gram_matrix = u@u.T
                try:
                    ginv = np.linalg.inv(gram_matrix)
                except np.linalg.LinAlgError:
                    if v is None:
                        raise
                    return 1e15, np.zeros_like(x)
                if np.max(np.diag(ginv)) > 1e14 or np.min(np.diag(ginv)) < 1-1e-6:
                    if v is None:
                        raise ValueError("Ill-conditioned Gram matrix")
                    return 1e15, np.zeros_like(x)
                angular = theta/2*(np.diag(ginv)-1)
                homogeneous += sum(angular)
                beta += angular@(1/r**2)
                linear += angular@(1/r)
            elif theta:
                # Pair angular Barta multiplier exp(-k z), k fixed independently
                # of radii within the angular differentiation.
                # Match the potential's slope at z=0 for reference beta=2.
                H = 1+1/a**2+1/b**2
                factor = 1 if self.collective else N-1
                rate = factor*(A+2)*a*b/(2*theta*A**1.5*H)
                k = .85*rate/(.85+rate)
                if self.collective:
                    K = np.zeros((N,N))
                    K[i,j] = K[j,i] = k
                    S = K@u
                    t = np.sum(S*u,axis=1)
                    profile = 2*t+np.sum(S*S,axis=1)-t*t
                    angular = -theta/2*profile
                    homogeneous += sum(angular)
                    beta += angular@(1/r**2)
                    linear += angular@(1/r)
                else:
                    profile = 2*k*z+k*k*(1-z*z)
                    coef = -theta/(2*(N-1))
                    homogeneous += 2*coef*sum(profile)
                    beta += coef*(1/a**2+1/b**2)@profile
                    linear += coef*(1/a+1/b)@profile

        h, left, right = hats(r)
        order = np.argsort(r)
        base = homogeneous-Z*sum(r)
        feat = np.r_[beta, linear-Z*N, -h.sum(axis=0)]
        if v is None:
            return base, feat, r[order]
        bs, ds = gap_values
        chosen = order[:len(bs)]
        moments, dmoments = moment(r[chosen], bs, ds, self.ramp)
        value = base+feat@v[:len(feat)]+moments@v[len(feat):]
        field = v[2:2+len(KNOTS)]
        slope = (field[right]-field[left])/(KNOTS[right]-KNOTS[left])
        slope[r >= KNOTS[-1]] = 0
        radial_grad = -Z-slope
        radial_grad[chosen] += dmoments*v[len(feat):]
        beta_v, alpha = v[:2]
        numer = A+alpha*R+beta_v
        if outer:
            radial_grad[outer_ids] += 2/np.sqrt(3)
            part_i = (2*a+alpha)*inv-numer*inv**2
            part_j = (2*b+alpha)*inv-numer*inv**2
            if self.screen_tail != "triangle" and collective > triangle:
                radial_grad[outer_ids] -= 3*beta_v*r[outer_ids]/np.linalg.norm(r[outer_ids])**3
            else:
                np.add.at(radial_grad, i[outer_pair], -beta_v*inv[outer_pair]**2)
                np.add.at(radial_grad, j[outer_pair], -beta_v*inv[outer_pair]**2)
            np.add.at(radial_grad, i0, part_i[~outer_pair])
            np.add.at(radial_grad, j0, part_j[~outer_pair])
            return value, r*radial_grad
        np.add.at(radial_grad, i, (2*a+alpha)*inv-numer*inv**3*(a-b*z))
        np.add.at(radial_grad, j, (2*b+alpha)*inv-numer*inv**3*(b-a*z))
        dot_grad = numer*inv**3*a*b
        grad_u = np.zeros_like(u)
        if theta and gram:
            radial_grad += angular*(-2*beta_v/r**3-alpha/r**2)
            gram_grad = -theta/2*(ginv*(1+alpha/r+beta_v/r**2))@ginv
            grad_u = 2*gram_grad@u
        elif theta:
            dk_da = k*(1-k/.85)*(2*a/(A+2)+1/a-3*a/A+2/(a**3*H))
            dk_db = k*(1-k/.85)*(2*b/(A+2)+1/b-3*b/A+2/(b**3*H))
            if self.collective:
                paw = 1+alpha/r+beta_v/r**2
                pt = paw*(2-2*t)
                grad_u = -theta/2*(pt[:,None]*S+K@(pt[:,None]*u)+2*K@(paw[:,None]*S))
                dprofile = -theta/2*((pt[i]+pt[j])*z
                    +2*paw[i]*np.sum(S[i]*u[j],axis=1)+2*paw[j]*np.sum(S[j]*u[i],axis=1))
                radial_grad += angular*(-2*beta_v/r**3-alpha/r**2)
                np.add.at(radial_grad,i,dprofile*dk_da)
                np.add.at(radial_grad,j,dprofile*dk_db)
            else:
                pweight = 2+alpha*(1/a+1/b)+beta_v*(1/a**2+1/b**2)
                dp_dk = 2*z+2*k*(1-z*z)
                np.add.at(radial_grad,i,coef*(pweight*dp_dk*dk_da+profile*(-alpha/a**2-2*beta_v/a**3)))
                np.add.at(radial_grad,j,coef*(pweight*dp_dk*dk_db+profile*(-alpha/b**2-2*beta_v/b**3)))
                dot_grad += coef*pweight*(2*k-2*k*k*z)
        np.add.at(grad_u, i, dot_grad[:, None]*u[j])
        np.add.at(grad_u, j, dot_grad[:, None]*u[i])
        grad_dir = (grad_u-u*np.sum(u*grad_u, axis=1)[:, None])/norm[:, None]
        return value, np.r_[r*radial_grad, grad_dir.ravel()]

    def seeds(self, rng, count):
        N = self.N
        triangle = np.array([[1.,0,0],[-.5,np.sqrt(.75),0],[-.5,-np.sqrt(.75),0]])
        tetra = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/np.sqrt(3)
        for k in range(count):
            r = np.exp(rng.uniform(-2.8, 1.7, N))
            shell = k % (N+1)
            scale = [1, 2.5, 6, 14, 40, 130, 600, 1600][(k//(N+1)) % 8]
            w = rng.normal(size=(N, 3))
            w /= np.linalg.norm(w, axis=1)[:, None]
            if shell:
                r[-shell:] = scale*rng.uniform(.98, 1.02, shell)
                if shell == 2:
                    w[-2:] = [[1,0,0],[-1,0,0]]
                elif shell == 3:
                    w[-3:] = triangle
                elif shell == 4:
                    w[-4:] = tetra
                elif shell == 5:
                    w[-5:] = np.r_[triangle, [[0,0,1],[0,0,-1]]]
            if self.gram:
                w += rng.normal(scale=.025, size=w.shape)
            if self.angular_dim > 3:
                w = np.column_stack((w,rng.normal(scale=.1,size=(N,self.angular_dim-3))))
            yield np.log(r) if self.mode == "split" else np.r_[np.log(r), w.ravel()]

    def minimize(self, x, v, bs, ds):
        return minimize(self.evaluate, x, args=(v, (bs, ds)), jac=True, method="L-BFGS-B",
                        bounds=[(-12, np.log(4000))]*self.N+[(None,None)]*(len(x)-self.N),
                        options=dict(maxiter=230, ftol=5e-11, gtol=3e-6, maxls=35))


def moment(q, bs, ds, ramp=0.):
    if ramp:
        value = np.maximum(q-bs, 0)**2-np.clip((q-bs+ramp)/ramp,0,1)/(2*ds)
        derivative = 2*np.maximum(q-bs,0)-((bs-ramp < q)&(q < bs))/(2*ds*ramp)
        return value, derivative
    value = np.maximum(q-bs, 0)**2-np.minimum(q/bs, 1)/(2*ds)
    derivative = 2*np.maximum(q-bs, 0)-(q < bs)/(2*ds*bs)
    return value, derivative


def exchange(args):
    start = time.monotonic()
    Z, N, upper = CASES[args.case]
    if args.upper is not None:
        upper = args.upper
    order = args.order if args.order is not None else (1 if N == 4 else 2)
    choices = [gap_choices(Z, N, upper, j) for j in range(1, order+1)]
    if args.mode == "split" and args.theta:
        raise ValueError("Angular recovery is only implemented in full geometry")
    if args.gram and (N != 3 or not args.theta or args.mode != "full"):
        raise ValueError("Gram recovery requires three directions and theta>0")
    if args.bs:
        rows = [outward_gap(Z, N, upper, j, b) for j, b in enumerate(args.bs, 1)]
    else:
        rows = [min(g, key=lambda x: abs(float(Fraction(x["b"]))-b))
                for g, b in zip(choices, [1.2 if Z == 3 else 1.5, 2.35 if Z == 3 else 3])]
    rng = np.random.default_rng(args.seed)
    geometry = Geometry(Z, N, args.mode, args.theta, args.gram, args.split_beta, args.collective, args.ramp)
    xs = list(geometry.seeds(rng, 100))
    if args.extra:
        for path in args.extra:
            extra = json.loads(Path(path).read_text())
            for config in extra[-1]["witnesses"]:
                if len(config) == len(xs[0]):
                    xs.append(np.array(config))
    features = [geometry.features(x) for x in xs]
    v = np.r_[2., 0., np.zeros(len(KNOTS)), np.full(order, .4)]
    cuts = []
    records = []
    slope_A, slope_B = [], []
    width = len(v)

    for k, distance in enumerate(np.diff(KNOTS)):
        row = np.zeros(width+2)
        row[2+k], row[3+k] = -1, 1
        slope_A.extend([row, -row])
        slope_B.extend([distance*(12 if KNOTS[k] < 4 else 3),
                        distance*(12 if KNOTS[k] < 4 else 3)])

    def gap_arrays(regions):
        return tuple(np.array([float(Fraction(row[s])) for row in regions])
                     for s in ("b", "d"))

    def augmented(regions):
        bs, ds = gap_arrays(regions)
        q = np.array([row[2][:order] for row in features])
        return np.column_stack((np.array([row[1] for row in features]), moment(q, bs, ds, args.ramp)[0]))

    def lp(regions):
        points = augmented(regions)
        # geo_slack <= base + features @ v; radial_bound <= affine upper cuts.
        m = len(points)
        ga = np.column_stack((-points, np.zeros(m), np.ones(m)))
        ra = np.column_stack((-np.array([c[1] for c in cuts]), np.ones(len(cuts)), np.zeros(len(cuts))))
        rhs = np.r_[[row[0] for row in features], [c[0] for c in cuts], slope_B]
        obj = np.r_[upper, np.zeros(width-1), -1, -1]
        beta_bounds = ((args.beta,args.beta) if args.beta is not None else (.15, 5))
        bounds = [beta_bounds, (0,args.alpha), (0,0)]+[(-250,250)]*(len(KNOTS)-1)
        bounds += [(0,15)]*order+[(None,None)]*2
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", OptimizeWarning)
            opt = linprog(obj, A_ub=np.vstack((ga,ra,slope_A)), b_ub=rhs,
                          bounds=bounds, method="highs", options={"threads":1})
        if not opt.success:
            raise RuntimeError(opt.message)
        return -float(opt.fun), opt.x[:width]

    for iteration in range(args.rounds):
        for _ in range(20):
            e, grad, _, _ = radial(v, Z, N, args.theta)
            cuts.append((e-grad@v, grad))
            score, candidate = lp(rows)
            change = np.max(np.abs(candidate-v))
            v = candidate
            if change < 5e-5:
                break

        if not args.bs and iteration in (1, 3, 6, 10, 14):
            for j in range(order):
                alternatives = [rows[:j]+[row]+rows[j+1:] for row in choices[j]]
                rows = max(alternatives, key=lambda regions: lp(regions)[0])
            score, v = lp(rows)

        bs, ds = gap_arrays(rows)
        raw = np.array([f[0] for f in features])
        val = raw+augmented(rows)@v
        prior, used = [], []
        for index in val.argsort():
            rlog = np.sort(xs[index][:N])
            if all(np.max(np.abs(rlog-old)) > .22 for old in used):
                prior.append(xs[index])
                used.append(rlog)
            if len(prior) >= 10:
                break
        fresh = list(geometry.seeds(rng, 56 if iteration == args.rounds-1 else 24))
        for x in prior+fresh:
            opt = geometry.minimize(x, v, bs, ds)
            if opt.fun < 1e12:
                xs.append(opt.x)
                features.append(geometry.features(opt.x))

        val = np.array([f[0] for f in features])+augmented(rows)@v
        e, _, levels, occupied = radial(v, Z, N, args.theta, 2000, 2000)
        diagnostic = e+min(val)-upper*v[0]
        worst = int(np.argmin(val))
        seconds = time.monotonic()-start
        print(args.case, args.mode, args.theta, iteration, "finite LP", round(score,6),
              "searched", round(diagnostic,6), "beta,alpha", np.round(v[:2],6),
              "b", bs, "r", np.round(features[worst][2],5), "s", round(seconds,2), flush=True)
        records.append(dict(case=args.case, Z=Z, N=N, U=upper, round=iteration,
                            mode=args.mode, theta=args.theta, gram=args.gram, collective=args.collective, ramp=args.ramp,
                            split_beta=args.split_beta, finite_lp=score,
                            searched_margin=float(diagnostic), screened_geometry=float(min(val)),
                            spectral_sum=float(e), radial_levels=levels, occupied=occupied,
                            beta=float(v[0]), alpha=float(v[1]), knots=KNOTS.tolist(),
                            screen=v[2:2+len(KNOTS)].tolist(), weights=v[-order:].tolist(),
                            gaps=rows, worst_r=features[worst][2].tolist(),
                            worst_x=xs[worst].tolist(),
                            witnesses=[xs[j].tolist() for j in val.argsort()[:20]],
                            seconds=seconds, configs=len(features),
                            status="finite-dimensional numerical search only"))
        Path(args.output).write_text(json.dumps(records, indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=CASES)
    parser.add_argument("mode", choices=["split","full"])
    parser.add_argument("output")
    parser.add_argument("--theta", type=float, default=0.)
    parser.add_argument("--gram", action="store_true")
    parser.add_argument("--collective", action="store_true")
    parser.add_argument("--ramp", type=float, default=0.)
    parser.add_argument("--rounds", type=int, default=15)
    parser.add_argument("--seed", type=int, default=92313)
    parser.add_argument("--order", type=int, choices=[1,2])
    parser.add_argument("--alpha", type=float, default=2.)
    parser.add_argument("--beta", type=float)
    parser.add_argument("--upper", type=float)
    parser.add_argument("--bs", type=float, nargs="+")
    parser.add_argument("--extra", nargs="*")
    parser.add_argument("--split-beta", choices=["triangle","collective"], default="collective")
    exchange(parser.parse_args())
