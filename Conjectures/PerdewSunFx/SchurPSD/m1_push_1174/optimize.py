"""Sample, price PSD rank-one columns, and refine Gaussian majorants."""

import argparse
import ctypes
import json
from pathlib import Path
import warnings

import numpy as np
from scipy import sparse
from scipy.optimize import OptimizeWarning, linprog

Q = [
    (1,), (3, -1), (15, -10, 1), (105, -105, 21, -1),
    (945, -1260, 378, -36, 1), (10395, -17325, 6930, -990, 55, -1),
]
NORMAL = np.array([1732051, 1000000, 447214, 169031, 56344, 16988]) / 10**6
BASE = Path(__file__).resolve().parent.parent / "m1_all_density"
C_ONE = 1.091817


def load(path):
    data = json.loads(Path(path).read_text())
    denominator = data.get("denominator", 1)
    if "blocks" not in data:
        data["blocks"] = [
            dict(kind="exchange", widths=data["gaussian_widths"],
                 orders=[1]*len(data["gaussian_widths"]), factors=data["gram_factors"])
        ]
    if denominator != 1:
        data["alpha"] /= denominator
        for key in ("knots", "h"):
            data[key] = [v/denominator for v in data[key]]
        for b in data["blocks"]:
            b["widths"] = [v/denominator for v in b["widths"]]
            b["factors"] = [[v/denominator for v in row] for row in b["factors"]]
        del data["denominator"]
    return data


class Block:
    def __init__(self, kind, widths, orders, factors):
        self.kind, self.widths, self.orders = kind, np.asarray(widths), np.asarray(orders)
        self.n = len(widths)
        if (self.n == 0 or len(orders) != self.n or np.any(self.widths <= 0)
                or np.any((self.orders < 0) | (self.orders > 5))
                or np.any(self.orders % 2 != self.orders[0] % 2)):
            raise ValueError("A Gaussian Gram block needs positive widths and a single parity.")
        self.i, self.j = np.triu_indices(self.n)
        self.directions = np.asarray(factors).reshape(-1, self.n)
        self.multiplier = np.where(self.i == self.j, 1.0, 2.0)
        self.transform = None

    def whiten(self, cutoff):
        a, b = self.widths[:, None], self.widths[None, :]
        m, k = self.orders[:, None], self.orders[None, :]
        n = (m+k)//2
        r = 2*a*b/(a*a+b*b)
        constants = np.array([q[0] for q in Q])
        overlap = r**(n+1.5)*(b/a)**(m-n)*NORMAL[m]*NORMAL[k]*constants[n]/3
        eig, vec = np.linalg.eigh(overlap)
        keep = eig>cutoff
        self.transform = vec[:, keep]/np.sqrt(eig[keep])
        squared_norm = np.einsum("ki,ij,kj->k",self.directions,overlap,self.directions)
        self.directions /= np.sqrt(squared_norm[:, None])

    def packed(self, theta, u):
        """Ordered sum of t^3 F terms for each triangular Gram entry."""
        i, j = self.i, self.j
        a = self.pair_terms(theta, u, i, j)
        mixed = i != j
        if np.any(mixed):
            a[:, mixed] += self.pair_terms(theta, u, j[mixed], i[mixed])
        return (2 * theta**3 * u)[:, None] * a

    def pair_terms(self, theta, u, i, j):
        """Ordered F(1, theta, u) coefficients from radial Fourier integration."""
        t, u = theta[:, None], u[:, None]
        p, q = self.widths[i], self.widths[j]
        m, k = self.orders[i], self.orders[j]
        n = (m+k)//2
        r = 2*p*q/(p*p + (q*t)**2)
        x = (r*p*q/2)*(t*u)**2
        poly = np.zeros_like(x)
        for degree in range(int(max(n)), -1, -1):
            poly *= x
            poly += [Q[s][degree] if degree <= s else 0 for s in n]
        # The spectral factors are t^(-k-1) and p^(-m-3/2) q^(-k-3/2).
        # The radial moment contributes t^(m+k+3) and (-Delta)^n.
        return (t**(m+2)*r**(n+1.5)*(q/p)**(m-n)/3)*poly*np.exp(-x/2)*NORMAL[m]*NORMAL[k]

    def features(self, packed):
        return packed @ (self.directions[:, self.i]*self.directions[:, self.j]).T

    def prices(self, dual, packed):
        matrix = np.empty((self.n, self.n))
        matrix[self.i, self.j] = (dual @ packed)/self.multiplier
        matrix[self.j, self.i] = matrix[self.i, self.j]
        if self.transform is None:
            return np.linalg.eigh(matrix)
        eig, vec = np.linalg.eigh(self.transform.T@matrix@self.transform)
        return eig, self.transform@vec

    def export(self, factors):
        return dict(kind=self.kind, widths=self.widths.tolist(),
                    orders=self.orders.tolist(), factors=factors.tolist())


def assert_psd_on_3d_cloud(trials=1000, seed=1174):
    """Exercise the ordered kernel on 60 points with heterogeneous scales."""
    rng = np.random.default_rng(seed)
    families = [
        Block("exchange-even", [0.8, 2.3, 6.1, 6.1, 0.8, 2.3], [0, 0, 2, 2, 4, 4], []),
        Block("exchange-odd", [0.8, 2.3, 6.1, 6.1, 0.8, 2.3], [1, 1, 3, 3, 5, 5], []),
        Block("geometry", [1.9, 2.4, 3.8, 6.2, 13, 26], [1]*6, []),
    ]
    stats = {block.kind: [0.0, np.inf, np.inf] for block in families}
    for _ in range(trials):
        pts = rng.normal(size=(60, 3)) * rng.choice([.03, .19, .72, 1.6], (60, 1))
        scale = np.exp(rng.uniform(-2.5, 2.5, 60))
        dist = np.linalg.norm(pts[:, None, :] - pts[None, :, :], axis=-1)
        theta = (scale[None, :] / scale[:, None]).ravel()
        u = (scale[:, None] * dist).ravel()
        w = rng.normal(size=(60, 4))
        w /= np.linalg.norm(w, axis=0)
        for block in families:
            # Random signed coefficients create dense PSD Gram matrices.
            factors = rng.normal(size=(rng.integers(1, 7), block.n)) / block.n
            gram = factors.T @ factors
            row, col = np.indices(gram.shape).reshape(2, -1)
            kernel = scale[:, None] * (
                block.pair_terms(theta, u, row, col) @ gram.ravel()
            ).reshape(60, 60)
            asymmetry = float(np.max(np.abs(kernel-kernel.T)))
            eig = float(np.linalg.eigvalsh(kernel)[0])
            quadratic = float(np.min(np.sum(w*(kernel@w), axis=0)))
            assert asymmetry < 1e-12, (block.kind, "symmetry", asymmetry)
            assert eig >= -1e-11, (block.kind, "eigenvalue", eig)
            assert quadratic >= -1e-11, (block.kind, "quadratic form", quadratic)
            stats[block.kind][0] = max(stats[block.kind][0], asymmetry)
            stats[block.kind][1] = min(stats[block.kind][1], eig)
            stats[block.kind][2] = min(stats[block.kind][2], quadratic)
    for kind, (sym, eig, quadratic) in stats.items():
        print(f"PSD {kind}: {trials} clouds x 60, max asymmetry={sym:.3g}, "
              f"min eigenvalue={eig:.3g}, min signed quadratic={quadratic:.3g}", flush=True)
    return stats


def radial_matrix(u, knots):
    index = np.clip(np.searchsorted(knots, u, side="right") - 1, 0, len(knots)-2)
    fraction = (u-knots[index])/(knots[index+1]-knots[index])
    active = u <= knots[-1]
    i, r, f = index[active], np.flatnonzero(active), fraction[active]
    return sparse.coo_matrix((np.r_[1-f, f], (np.tile(r, 2), np.r_[i, i+1])),
                             shape=(len(u), len(knots))).tocsc()


def matrices(points, knots, blocks, price):
    t, u = points.T
    one = sparse.csc_matrix((-t**3*u*(1+t))[:, None])
    h = -(radial_matrix(u, knots)+radial_matrix(t*u, knots).multiply(t[:, None]**6))
    fixed = sparse.hstack((one, h), format="csc")
    floor = sparse.hstack((sparse.csc_matrix(one.shape), h), format="csc")
    has_geometry = any(b.kind == "geometry" for b in blocks)
    packed, initial = [], []
    for b in blocks:
        if price:
            features = b.packed(t, u)
            packed.append(features)
            good = b.features(features)
        else:
            good = np.concatenate([
                b.features(b.packed(t[start:start+1500], u[start:start+1500]))
                for start in range(0, len(t), 1500)
            ])
        initial.append(np.vstack((good, good if b.kind == "geometry" else np.zeros_like(good)))
                       if has_geometry else good)
    rhs = -t**3
    # The second row family controls the zero branch of the pair defect.
    return ((sparse.vstack((fixed, floor), format="csc"), np.r_[rhs, np.zeros(len(t))])
            if has_geometry else (fixed, rhs)), packed, initial


def save(path, data):
    temp = path.with_suffix(".partial")
    temp.write_text(json.dumps(data, indent=2)+"\n")
    temp.replace(path)


def fit(points, knots, blocks, args, rounds):
    (fixed, rhs), packed, active = matrices(points, knots, blocks, rounds > 0)
    dt = np.diff(knots)
    cost = np.zeros(len(knots))
    cost[:-1] += (4*np.pi/6)*dt*(2*knots[:-1]+knots[1:])
    cost[1:] += (4*np.pi/6)*dt*(knots[:-1]+2*knots[1:])
    t, u = points.T
    weight = 1/np.maximum(t, 0.1)**2
    margin = args.margin*np.maximum(0, np.minimum(1, (1.66-u)/0.16))
    adjusted_rhs = rhs - (np.r_[margin, margin] if len(rhs) > len(t) else margin)
    if len(rhs) > len(t):
        weight = np.r_[weight, weight]
    fixed = fixed.multiply(weight[:, None]).tocsc()
    for iteration in range(rounds+1):
        obj = np.r_[1, cost, np.full(sum(x.shape[1] for x in active), args.penalty)]
        bounds = ([(0, None)]*len(knots)+[(0, 0)]
                  +[(1, 1) if args.freeze else (0, None)]*(len(obj)-1-len(knots)))
        problem = sparse.hstack((fixed, np.column_stack(active)*weight[:, None]), format="csc")
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore", category=OptimizeWarning, message="Unrecognized options")
            sol = linprog(obj, A_ub=problem, b_ub=adjusted_rhs*weight, bounds=bounds, method=args.solver,
                          options=dict(threads=1, primal_feasibility_tolerance=1e-9,
                                       dual_feasibility_tolerance=1e-9))
        if not sol.success:
            raise RuntimeError(sol.message)
        alpha, h = sol.x[0], sol.x[1:1+len(knots)]
        offset = 1+len(knots)
        data = dict(alpha=alpha, h=h.tolist(), knots=knots.tolist(),
                    numeric_objective=alpha+float(cost@h), constraint_count=len(rhs), blocks=[])
        for b in blocks:
            w = sol.x[offset:offset+len(b.directions)]
            data["blocks"].append(b.export(np.sqrt(w[w>0, None])*b.directions[w>0]))
            offset += len(w)
        dual = sol.ineqlin.marginals*weight
        gains = []
        if iteration < rounds:
            for idx, b in enumerate(blocks):
                prices = dual[:len(t)]
                if b.kind == "geometry":
                    prices = prices+dual[len(t):]
                eig, vec = b.prices(prices, packed[idx])
                gains.append(float(eig[-1]))
                add = vec[:, -args.price:][:, eig[-args.price:] > args.penalty + 1e-10].T
                new = packed[idx] @ (add[:, b.i]*add[:, b.j]).T
                if len(rhs) > len(t):
                    new = np.vstack((new, new if b.kind == "geometry" else np.zeros_like(new)))
                b.directions = np.vstack((b.directions, add))
                active[idx] = np.column_stack((active[idx], new))
        data["pricing_eigenvalues"] = gains
        assert data["numeric_objective"] >= C_ONE, (
            "Sampled LP fell below the one-electron bound. Rejecting the candidate.",
            data["numeric_objective"],
        )
        save(args.output, data)
        print(f"iter={iteration} C={data['numeric_objective']:.12f} alpha={alpha:.8f} "
              f"constraints={len(rhs)} columns={[len(b.directions) for b in blocks]} "
              f"price={gains}", flush=True)
        if not any(g > args.penalty + 1e-10 for g in gains):
            break
    return data


def grids(knots, size, dense=False):
    if dense:
        t = np.unique(np.r_[np.geomspace(1e-7, .1, 181),
                            np.linspace(.00025, 1, size+1),
                            1-np.geomspace(1e-8, .08, 101)])
        u = np.unique(np.r_[knots, np.linspace(0, 4, 4*size+1),
                            np.linspace(0, .2, size+1), np.geomspace(1e-7, .2, 251), 1e-5])
    else:
        t = np.unique(np.r_[np.linspace(.025, 1, size), np.linspace(.91, 1, 13),
                            np.geomspace(.0001, .025, 9)])
        u = np.unique(np.r_[knots, np.linspace(0, 2, size*2+1), [2.5, 3, 4],
                            np.geomspace(1e-5, .23, 65)])
    return t, u


def sample_points(knots, blocks, size):
    t, u = grids(knots, size)
    width = max(np.max(b.widths) for b in blocks)
    small = np.geomspace(min(1e-5, .002/width), .22, 101)
    core = np.unique(np.r_[u, small])
    tails = np.geomspace(.25, 4, 27)
    points = []
    for theta in t:
        radial = np.unique(np.r_[core, tails/theta])
        points.append(np.column_stack((np.full(len(radial), theta), radial)))
    return np.vstack(points)


class FastBlock:
    def __init__(self, block):
        self.kind = block.kind
        gram = block.directions.T@block.directions
        i, j = np.nonzero(gram)
        m, k = block.orders[i], block.orders[j]
        order = (m+k)//2
        widths, inverse = np.unique(block.widths, return_inverse=True)
        pairs, self.group = np.unique(np.column_stack((inverse[i], inverse[j])), axis=0, return_inverse=True)
        self.p, self.q = widths[pairs[:, 0]], widths[pairs[:, 1]]
        self.m, self.power = m+5, order+1.5
        self.base = 2*gram[i, j]*NORMAL[m]*NORMAL[k]*(self.q[self.group]/self.p[self.group])**(m-order)/3
        self.poly = np.array([Q[n]+(0,)*(5-n) for n in order]).T
        self.evaluate = ctypes.CDLL(str(Path(__file__).with_name("scan_kernel.so"))).evaluate
        vector = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
        self.evaluate.argtypes = [ctypes.c_int, vector, vector, ctypes.c_int, vector, vector]
        self.evaluate.restype = None

    def values(self, t, u):
        r = 2*self.p*self.q/(self.p**2+(self.q*t)**2)
        v = r*(self.p*self.q/2)*t*t
        m = len(v)
        w = self.base*t**self.m*r[self.group]**self.power
        coeff = np.ascontiguousarray(np.array([
            np.bincount(self.group, weights=w*poly, minlength=m) for poly in self.poly
        ]).T)
        result = np.empty_like(u)
        self.evaluate(m, v, coeff, len(u), u, result)
        return result


def scan(data, size, collect, details=False):
    knots, h = np.asarray(data["knots"]), np.asarray(data["h"])
    tgrid, ugrid = grids(knots, size, dense=True)
    blocks = [Block(**b) for b in data["blocks"]]
    fast = [FastBlock(b) for b in blocks if len(b.directions)]
    band = np.unique(np.r_[np.geomspace(1e-7, .02, 310), np.linspace(.02,.18,401),
                          np.linspace(.18, 4, 350)])
    regions = len(band)
    region = np.searchsorted(band, ugrid)
    peak = {}
    worst = (-np.inf, 0, 0)
    worst_normalized = (-np.inf, 0, 0)
    for t in tgrid:
        u = np.r_[ugrid, np.geomspace(max(4*t,.005), 4, 105)/t] if t < 1 else ugrid
        required = t**3*(1-data["alpha"]*u*(1+t))
        geometry = np.zeros_like(u)
        for b in fast:
            value = b.values(t, u)
            if b.kind == "geometry":
                geometry += value
            else:
                required += value
        if any(b.kind == "geometry" for b in blocks):
            required = np.maximum(0, required) + geometry
        err = required - np.interp(u, knots, h, right=0) - t**6*np.interp(t*u, knots, h, right=0)
        j = np.argmax(err)
        if err[j] > worst[0]:
            worst = (float(err[j]), float(t), float(u[j]))
        if err[j]/t**3 > worst_normalized[0]:
            worst_normalized = (float(err[j]/t**3), float(t), float(u[j]))
        if collect:
            # Use the worst points in each radial band and several independent theta bands.
            for idx in np.flatnonzero(err > collect*t**3):
                key = (min(49, int(t*50)), int(region[idx]) if idx < len(ugrid) else regions+int(t*u[idx]*25))
                score = err[idx]/t**3
                if key not in peak or peak[key][0]<score:
                    peak[key] = (float(score), float(t), float(u[idx]))
    print(f"scan {len(tgrid)} x {len(ugrid)} plus dilated tails: "
          f"max residual={worst[0]:.12g} theta={worst[1]:.12g} u={worst[2]:.12g}; "
          f"normalized={worst_normalized[0]:.12g} at {worst_normalized[1:]}", flush=True)
    points = np.array([(t, u) for _, t, u in sorted(peak.values(), reverse=True)[:2800]]).reshape(-1, 2)
    return (points, worst, worst_normalized) if details else points


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed", type=Path, default=BASE/"gaussian_expanded.json")
    p.add_argument("--output", type=Path)
    p.add_argument("--psd-only", action="store_true")
    p.add_argument("--mode", choices=["full", "odd", "compact", "compact-hermite", "fixed", "scan"], default="full")
    p.add_argument("--geometry", action="store_true")
    p.add_argument("--append-grid", type=Path)
    p.add_argument("--size", type=int, default=28)
    p.add_argument("--rounds", type=int, default=16)
    p.add_argument("--price", type=int, default=7)
    p.add_argument("--refine", type=int, default=0)
    p.add_argument("--scan-size", type=int, default=220)
    p.add_argument("--margin", type=float, default=1e-5)
    p.add_argument("--penalty", type=float, default=1e-11)
    p.add_argument("--freeze", action="store_true")
    p.add_argument("--widths", type=float, nargs="+")
    p.add_argument("--add-short-knots", type=int, default=0)
    p.add_argument("--price-refine", type=int, default=0)
    p.add_argument("--solver", choices=["highs-ds", "highs-ipm"], default="highs-ds")
    p.add_argument("--compress", type=int, default=0)
    p.add_argument("--whiten", type=float, default=0)
    args = p.parse_args()
    if args.psd_only:
        assert_psd_on_3d_cloud()
        return
    if args.mode != "scan" and args.output is None:
        p.error("--output is required when fitting")
    historical = load(args.seed)
    if args.mode == "scan":
        scan(historical, args.scan_size, 0)
        return
    knots = historical["knots"]
    blocks = []
    if args.mode == "fixed":
        blocks = [Block(**b) for b in historical["blocks"] if len(b["factors"])]
    elif args.mode.startswith("compact"):
        widths = args.widths or [.85, 1.65, 2.85, 4.4, 6.9, 11.2, 21, 49]
        knots = np.unique(np.r_[0, np.geomspace(.0015, .18, 15), np.linspace(.2, 1.7, 34)])
        order_sets = [[1]] if args.mode == "compact" else [[1, 3, 5], [0, 2, 4]]
        for orders in order_sets:
            blocks.append(Block("exchange", np.tile(widths, len(orders)),
                                np.repeat(orders, len(widths)), np.eye(len(widths)*len(orders))))
    else:
        old = historical["blocks"][0]
        widths = np.unique(old["widths"] + [255, 315, 385, 480] + (args.widths or []))
        knots = np.unique(np.r_[knots, np.geomspace(1e-5, .003, 15)])
        for orders in ([[1, 3, 5], [0, 2, 4]] if args.mode == "full" else [[1]]):
            w = np.tile(widths, len(orders))
            m = np.repeat(orders, len(widths))
            start = np.eye(len(w))
            if orders[0] == 1:
                f = np.asarray(old["factors"])
                if any(x != 1 for x in old["orders"]):
                    raise ValueError("Expansion expects a seed with only order one.")
                prior = np.zeros((len(f), len(w)))
                prior[:, np.searchsorted(widths, old["widths"])] = f
                start = np.vstack((start, prior / np.linalg.norm(prior, axis=1)[:, None]))
            blocks.append(Block("exchange", w, m, start))
    if args.geometry:
        w = np.geomspace(2, 26, 20)
        blocks.append(Block("geometry", w, np.ones(len(w), dtype=int), np.eye(len(w))))
    if args.whiten:
        for block in blocks:
            block.whiten(args.whiten)
    if args.add_short_knots:
        knots = np.unique(np.r_[knots, np.geomspace(1e-5,.06,args.add_short_knots),
                                np.linspace(.005,.085,args.add_short_knots)])
    if any(b.kind == "geometry" or np.any(b.orders != 1) for b in blocks):
        assert_psd_on_3d_cloud()
    points = sample_points(knots, blocks, args.size)
    if args.append_grid:
        points = np.unique(np.vstack((points, np.loadtxt(args.append_grid, ndmin=2))), axis=0)
    data = fit(points, np.asarray(knots), blocks, args, 0 if args.mode == "fixed" else args.rounds)
    if args.mode != "fixed" or args.compress:
        for b, current in zip(blocks, data["blocks"]):
            if not current["factors"]:
                continue
            prior = np.asarray(current["factors"])
            if args.compress:
                _, singular, v = np.linalg.svd(prior, full_matrices=False)
                rank = min(args.compress, len(singular))
                prior = singular[:rank,None]*v[:rank]
            if args.price_refine:
                old = b.directions
                b.directions = np.vstack((old, prior / np.linalg.norm(prior, axis=1)[:, None]))
            elif args.compress:
                b.directions = prior
    for _ in range(args.refine):
        added = scan(data, args.scan_size, 2e-9)
        if not len(added):
            break
        points = np.unique(np.vstack((points, added)), axis=0)
        data = fit(points, np.asarray(knots), blocks, args, args.price_refine)
    if args.refine:
        _, peak, scaled_peak = scan(data, args.scan_size, 0, details=True)
        data["scan_peak"] = peak
        data["scaled_scan_peak"] = scaled_peak
        save(args.output, data)


if __name__ == "__main__":
    main()
