"""Exact closest-pair and diameter certificates for LJ and Morse clusters."""

from fractions import Fraction as F
from functools import lru_cache
import json
from math import comb
from time import monotonic

from .interval160 import Interval, Jet
from .potentials import LJSpec, MorseSpec
from .schema import SeparationResult, assert_no_clarabel


def _radial(potential, r):
    return potential._radial_energy(Interval.rational(r)).bounds()[0]


@lru_cache(maxsize=4096)
def field(potential, D):
    """Lower bound for V(a)+V(b) when a+b >= D, with 1024 directed cells."""
    D = F(D)
    if D <= 2:
        return F(-2)
    step = (D - 2) / 1024
    points = tuple(_radial(potential, 1 + k * step) for k in range(1024))
    return min(points[k] + points[-k-1] for k in range(512))


def _diameter_lower(n, potential, D, bounds):
    pair = _radial(potential, D)
    neighbors = n - 2
    profile = field(potential, D)
    total = F(-comb(neighbors, 2)) + pair + neighbors * profile
    if n - 2 in bounds:
        total = max(total, bounds[n - 2] + pair + neighbors * profile)
    if n - 1 in bounds:
        total = max(total, bounds[n - 1] + pair + neighbors * profile / 2)
    return total


def exact_diameter(n, potential, U, L_n_minus_1, L_n_minus_2, *, resolution=512):
    """Return a proved diameter upper bound, or None without a binding budget."""
    if n < 2 or type(resolution) is not int or resolution <= 0:
        raise ValueError("invalid diameter parameters")
    bounds = {n-1: F(L_n_minus_1), n-2: F(L_n_minus_2)}
    if U >= max(bounds.values()):
        return None
    asymptote = max(bounds[n-1] - F(n-2,2), bounds[n-2] - (n-2))
    if U >= asymptote:
        return None
    lo, hi = resolution, 2 * resolution

    def bound(i):
        return _diameter_lower(n, potential, F(i, resolution), bounds)

    while bound(hi) <= U:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if bound(mid) > U:
            hi = mid
        else:
            lo = mid
    return F(hi, resolution)


def star_budget(n, U, L_n_minus_1):
    return n - 2 + F(U) - F(L_n_minus_1)


def _base(n, bounds):
    return F(bounds.get(n, -comb(n, 2)))


def proof_energy_virial(n, U, L_n_minus_1, r):
    """LJ bound from the two star Cauchy inequalities and virial."""
    S, y = -F(U), F(r)**-6
    C = n - 2 - F(L_n_minus_1)
    if C <= 0 or S <= 0:
        return False
    # S=sum u²=sum u at a critical point. Deleting either endpoint and
    # optimizing dilation of the remaining cluster gives
    # (sum u_bg)² <= -L_(n-1)*sum u_bg². Cauchy for the other n-2
    # incident edges gives (S-u_e)² <= C*(S-u_e²).
    # u_e <= sqrt(S) <= sqrt(binomial(n,2)) <= n-1 for n>=2.
    upper = F(n - 1)
    return (y > upper or
            (2*(S-upper) >= C and (C+1)*y >= S and
             y*y + (S-y)**2 / C > S))


def _quadratic_min(a, b, lo, hi):
    minimum = min(lo*(a*lo+b), hi*(a*hi+b))
    if a > 0 and 2*a*lo < -b < 2*a*hi:
        minimum = min(minimum, -b*b/(4*a))
    return minimum


def _profile_min(coat, multiplier, u):
    return _quadratic_min(coat + multiplier, -2*coat-multiplier, *u.bounds())


def _clip(interval, lo, hi):
    return Interval(max(interval.lo, lo * interval.unit),
                    min(interval.hi, hi * interval.unit), interval.bits)


@lru_cache(maxsize=32768)
def _radial_u(potential, r):
    if isinstance(potential, LJSpec):
        return r.inverse_power(6)
    return ((1-r) * potential.rho).exp()


def _scaled_background(potential, n, bounds, D, shift):
    k = n - 2
    scale = (2+shift)**2/(4*(1+shift))
    lower = _base(k, bounds)
    if D > 2 and k >= 2:
        # At the dilation that normalizes shifted LJ, D' is at least
        # D*(2+shift)/(2*(1+shift)) (the ratio lies in (0,1]).
        normalized = D*(2+shift)/(2*(1+shift))
        if normalized > 2:
            lower = max(lower, _diameter_lower(k, potential, normalized, bounds))
    return scale * lower


def _bound_cell(potential, k, r, x, t, shift, weight, mix, classification, cutoff):
    z = x + t
    depth = (t*(2*x+t)-1).half()
    a, b = r*x, r*z
    regular, lower, upper = classification
    if regular:
        if cutoff is not None and depth.bounds()[0] > cutoff and a.hi < a.unit:
            return None
    elif depth.bounds()[1] < lower or (upper is not None and depth.bounds()[0] > upper) or a.lo > a.unit:
        return None
    left, right = weight
    if isinstance(potential, LJSpec):
        hx = _clip(-depth / x, -1, 1) / x
        hz = _clip((1+depth) / z, -1, 1) / z
    else:
        hx = _clip(-depth / x, -1, 1)
        hz = _clip((1+depth) / z, -1, 1)
    coat = 1 - mix/2
    u0, ua, ub = (_radial_u(potential, value) for value in (r, a, b))
    am, ap = (left*hx).bounds()
    bm, bp = (right*hz).bounds()
    # The sign of u(u-1) changes at u=1. Minimize the two exact
    # quadratic pieces rather than multiplying wide independent intervals.
    def bound(u, lower, upper):
        lo, hi = u.bounds()
        if lo >= 1:
            return _quadratic_min(coat*(1+shift)+lower, -coat*(2+shift)-lower, lo, hi)
        if hi <= 1:
            return _quadratic_min(coat*(1+shift)+upper, -coat*(2+shift)-upper, lo, hi)
        return min(_quadratic_min(coat*(1+shift)+upper, -coat*(2+shift)-upper, lo, F(1)),
                   _quadratic_min(coat*(1+shift)+lower, -coat*(2+shift)-lower, F(1), hi))

    return (_profile_min(F(1), shift+left+right, u0)/k +
            bound(ua, am, ap) + bound(ub, bm, bp))


def _tail(potential, k, r, x, shift, weights, mix):
    left, right = weights
    u = _radial_u(potential, Interval.rational(r.bounds()[0] * x)).bounds()[1]
    central = _profile_min(F(1), shift+left+right, _radial_u(potential, r))/k
    coat = 1-mix/2
    # The tail starts beyond r*x >= 1. Both u(u-1) are nonpositive.
    scales = (abs(left), abs(right))
    if isinstance(potential, LJSpec):
        scales = tuple(a/x for a in scales)
    return central + sum(_quadratic_min(coat*(1+shift)+v, -coat*(2+shift)-v, F(0), u)
                         for v in scales)


def _profile(potential, n, rlo, rhi, shift, weights, mix, classification, cutoff,
             target, max_boxes):
    k = n-2
    ahead, lower, upper = classification
    tail = F(max(2, -(-rlo.denominator // rlo.numerator)))
    radial = Interval.rational(rlo, rhi)
    if ahead and _tail(potential, k, radial, tail, shift, weights, mix) <= target:
        return None
    cells = [(rlo, rhi, F(1), tail, F(0), F(1), 0)]
    checked = 0
    while cells:
        a, b, c, d, e, f, depth = cells.pop()
        try:
            result = _bound_cell(potential, k, Interval.rational(a, b),
                                 Interval.rational(c, d), Interval.rational(e, f),
                                 shift, weights, mix, classification, cutoff)
        except ValueError:
            return None
        checked += 1
        if result is None or result > target:
            continue
        if checked >= max_boxes or depth >= 42:
            return None
        axis = max(range(3), key=(4*(b-a), d-c, f-e).__getitem__)
        endpoints = [[a,b], [c,d], [e,f]]
        x, y = endpoints[axis]
        mid = (x+y)/2
        for lo, hi in ((x,mid),(mid,y)):
            endpoints[axis] = [lo,hi]
            cells.append((*endpoints[0], *endpoints[1], *endpoints[2], depth+1))
    return checked


def interval_proof(n, potential, U, bounds, rlo, rhi, *, shift=F(0),
                   force=F(0), mix=F(0), max_boxes=20000):
    """Replay a 2D triangle profile independently of the ambient dimension.

    Triangle coordinates are x=a/r and t=(b-a)/r. An interval in r
    accounts for variation of the unscaled Morse force along the triangle.
    """
    shift, force, mix = F(shift), F(force), F(mix)
    if n < 3 or not 0 < rlo <= rhi < 1 or not 0 <= mix <= 1 or shift < 0:
        raise ValueError("invalid separation profile")
    if isinstance(potential, MorseSpec) and shift:
        raise ValueError("Morse separation requires zero dilation shift")
    scale = (2+shift)**2 / (4*(1+shift))
    background = scale*((1-mix)*_base(n-2, bounds)+mix*_base(n-1, bounds))
    target = (U-background)/(n-2)
    return _profile(potential, n, rlo, rhi, shift, (force/2, force/2), mix,
                    (True, None, None), None, target, max_boxes)


def _force_case_records(n, cutoff, depths):
    # For opposite groups, at least one pair has depths at or above the
    # two reported group maxima. A regular point may lie on either side.
    k = n - 2
    for left in range(k+1):
        for right in range(min(left, k-left)+1):
            intervals = tuple(zip(depths, depths[1:] + (None,)))
            for left_interval in (intervals if left else ((cutoff, None),)):
                for right_interval in (intervals if right else ((cutoff, None),)):
                    yield left, right, left_interval, right_interval


def _case_profiles(n, left, right, left_interval, right_interval, weights, cutoff):
    regular = n-2-left-right
    profiles = []
    if regular:
        profiles.append(((True, None, None), (weights, weights[::-1]), regular))
    for count, interval, rates in ((left,left_interval,weights), (right,right_interval,weights[::-1])):
        if count:
            lo, hi = interval
            profiles.append(((False, lo, hi), (rates,), 1))
            if count > 1:
                profiles.append(((False, cutoff, hi), (rates,), count-1))
    return profiles


def force_cases(n, potential, U, bounds, rlo, rhi, cutoff, depths, records,
                *, max_boxes=20000):
    """Verify classified opposite-side repulsion and the associated background field."""
    cutoff = F(cutoff)
    depths = tuple(map(F, depths))
    if n < 3 or not 0 < rlo <= rhi < 1 or cutoff < 0 or not depths or depths[0] != cutoff or any(
            a >= b for a,b in zip(depths,depths[1:])):
        raise ValueError("invalid backside split")
    checked = 0
    for case, proof in zip(_force_case_records(n, cutoff, depths), records, strict=True):
        left, right, l_interval, r_interval = case
        shift, wl, wr, mix = map(F, proof["rates"])
        if shift < 0 or not 0 <= mix <= 1 or (shift and isinstance(potential, MorseSpec)):
            raise ValueError("invalid force-case coefficients")
        D = rlo*(1+l_interval[0]+r_interval[0]) if right else F(0)
        background = ((1-mix)*_scaled_background(potential, n, bounds, D, shift)
                      + mix*(2+shift)**2/(4*(1+shift))*_base(n-1, bounds))
        profiles = _case_profiles(n, *case, (wl,wr), cutoff)
        if len(profiles) != len(proof["thresholds"]):
            raise ValueError("force-case profile mismatch")
        total = background
        for (kind, orientations, count), target in zip(profiles, proof["thresholds"]):
            target = F(target)
            for weights in orientations:
                result = _profile(potential, n, rlo, rhi, shift, weights, mix, kind,
                                  cutoff, target, max_boxes)
                if result is None:
                    return None
                checked += result
            total += count*target
        if total <= U:
            return None
    return checked


def _strict_root_bound(potential, energy, resolution):
    bracket = potential.short_root_bracket(energy)
    root_lo, _ = bracket.bounds()
    point = F(min(resolution-1,(root_lo*resolution).__floor__()), resolution)
    if point > 0 and _radial(potential,point) <= energy:
        point -= F(1,resolution)
    return point


def _tier3_proposal(n, potential, U, bounds, rlo, target, budget):
    mix_candidates = (F(0), F(1), F(1,2))
    shifts = (F(1), F(1,2), F(0), F(2)) if isinstance(potential,LJSpec) else (F(0),)
    forces = (F(4), F(2), F(1), F(1,2), F(6), F(0), F(1,4))
    if isinstance(potential,MorseSpec):
        forces += tuple(F(a,64) for a in range(33,96))

    candidates = [(shift,mix,force) for shift in shifts for mix in mix_candidates for force in forces]
    if isinstance(potential,MorseSpec):
        import numpy as np

        r = np.asarray([float(rlo),float((rlo+target)/2),float(target)])[:,None,None]
        x = np.linspace(1,max(2,float(1/rlo)),49)[None,:,None]
        t = np.linspace(0,1,49)[None,None,:]
        z = x+t
        h = (1-t*(2*x+t))/2
        y,a,b = (np.exp(float(potential.rho)*(1-p)) for p in (r,r*x,r*z))
        energies = a*(a-2)+b*(b-2)
        g = y*(y-1)+(n-2)/2*(h*a*(a-1)/x+(1-h)*b*(b-1)/z)
        lower = [(np.min(y*(y-2)+(n-2)*float(1-mix/2)*energies+float(force)*g)
                  +float((1-mix)*_base(n-2,bounds)+mix*_base(n-1,bounds)),
                  (shift,mix,force)) for shift,mix,force in candidates]
        candidates = [item for estimate,item in sorted(lower,reverse=True) if estimate>float(U)]
    for shift,mix,force in candidates:
        cells = interval_proof(n, potential, U, bounds, rlo, target, shift=shift,
                               force=force, mix=mix, max_boxes=budget)
        if cells is not None:
            return {"kind":"triangle","r":str(target),"shift":str(shift),
                    "force":str(force),"mix":str(mix),"cells":cells,"max_boxes":budget}
    return None


def _case_proposals(n, potential, U, bounds, rlo, rhi, cutoff, depths):
    """Choose force multipliers on sample triangles, then certify them exactly."""
    import numpy as np
    from scipy.optimize import linprog

    # Both radial endpoints and the midpoint take part in choosing multipliers.
    r = np.asarray([float(rlo), float((rlo+rhi)/2), float(rhi)])[:,None,None]
    x = np.linspace(1, max(2, int(np.ceil(1/float(rlo)))), 67)[None,:,None]
    t = np.linspace(0, 1, 67)[None,None,:]
    z = x+t
    depth = (t*(2*x+t)-1)/2
    lj = isinstance(potential, LJSpec)
    u = (lambda x: x**-6) if lj else (lambda x: np.exp(float(potential.rho)*(1-x)))
    k = n-2
    y,a,b = u(r),u(r*x),u(r*z)
    shape = np.broadcast_shapes(a.shape,b.shape)
    energy = lambda p: p*p-2*p
    v = y*(y-1)/k
    fa = np.broadcast_to(v-depth*a*(a-1)/x**(2 if lj else 1),shape).ravel()
    fb = np.broadcast_to(v+(1+depth)*b*(b-1)/z**(2 if lj else 1),shape).ravel()
    base = ((energy(a)+energy(b))+energy(y)/k).ravel()
    depth = np.broadcast_to(depth,shape)
    repulsive = np.broadcast_to(a>1,shape)
    records = []
    for case in _force_case_records(n, cutoff, depths):
        left,right,l_interval,r_interval = case
        D = rlo*(1+l_interval[0]+r_interval[0]) if right else F(0)
        best = None
        for shift in ((F(0),F(1),F(2)) if lj else (F(0),)):
            scale = (2+shift)**2/(4*(1+shift))
            background = _scaled_background(potential,n,bounds,D,shift)
            shifted = base + float(shift)*np.broadcast_to(v+a*(a-1)+b*(b-1),shape).ravel()
            mix = (-(energy(a)+energy(b)+float(shift)*(a*(a-1)+b*(b-1)))/2).ravel()
            source = []
            profiles = _case_profiles(n,*case,(0,1),cutoff)
            for i,(kind,orientations,count) in enumerate(profiles):
                regular,lo,hi = kind
                if regular:
                    keep = ~(repulsive & (depth>float(cutoff)))
                else:
                    keep = repulsive & (depth>=float(lo))
                    if hi is not None:
                        keep &= depth<=float(hi)
                ids = np.flatnonzero(keep.ravel())
                if len(ids) == 0:
                    ids = np.flatnonzero(repulsive.ravel())
                for weights in orientations:
                    source.append((i, ids, fa if weights[0] == 0 else fb,
                                   fb if weights[0] == 0 else fa))
            c = [0.,0.,float(background-scale*_base(n-1,bounds)),
                 *[-count for _,_,count in profiles]]
            rates = [1.,1.,.5]
            A, rhs, seen = [], [], set()
            for _ in range(65):
                added = False
                for step,(i, ids, a_coef,b_coef) in enumerate(source):
                    score = shifted[ids]+rates[0]*a_coef[ids]+rates[1]*b_coef[ids]+rates[2]*mix[ids]
                    j = ids[np.argmin(score)]
                    if (step,j) in seen:
                        continue
                    seen.add((step,j))
                    row = [-a_coef[j],-b_coef[j],-mix[j]]+[0.]*len(profiles)
                    row[3+i] = 1.
                    A.append(row)
                    rhs.append(shifted[j])
                    added = True
                if not added:
                    break
                fit = linprog(c,A_ub=A,b_ub=rhs,bounds=[(-24,24),(-24,24),(0,1),
                              *[(None,None)]*len(profiles)],method="highs")
                if not fit.success:
                    break
                rates = fit.x[:3]
            if not fit.success:
                continue
            value = float(background)-fit.fun
            if best is None or value>best[0]:
                best = value, shift, fit.x
        if best is None or best[0]<=float(U):
            return None
        value, shift, coefficients = best
        margin = value-float(U)
        rounded = [str(F(round(float(x)*65536),65536)) for x in coefficients[:3]]
        thresholds = [str(F(int(np.floor((x-margin/(2*k))*65536)),65536))
                      for x in coefficients[3:]]
        records.append({"rates":[str(shift),*rounded],"thresholds":thresholds})
    return records


def prove_separation(d, n, potential, U, subcluster_bounds, tau, *, triangle_boxes=1500,
                     try_force_cases=True, force_case_seconds=None):
    if d not in (2,3) or n < 2:
        raise ValueError("unsupported instance")
    if triangle_boxes <= 0 or (force_case_seconds is not None and force_case_seconds <= 0):
        raise ValueError("invalid separation budget")
    U, tau = F(U), F(tau)
    bounds = {int(k): F(v) for k,v in subcluster_bounds.items()}
    if any(k < 0 or k >= n or v > 0 for k,v in bounds.items()):
        raise ValueError("invalid subcluster bound")
    short, weak = potential.weak_edge_root_brackets(tau)
    short_upper = short.bounds()[1]
    lower = _strict_root_bound(potential, star_budget(n,U,_base(n-1,bounds)), 10000)
    if lower <= 0:
        raise ValueError("energy budget does not yield a positive closest-pair bound")
    proofs = [{"kind":"star","r":str(lower)}]
    target = F((short_upper*10000).__floor__()+1,10000)
    if lower <= short_upper and isinstance(potential,LJSpec):
        r = max(lower, target)
        while r > lower and not proof_energy_virial(n,U,_base(n-1,bounds),r):
            r -= F(1,10000)
        if r > lower:
            lower = r
            proofs.append({"kind":"virial","r":str(lower)})
    diameter = exact_diameter(n,potential,U,_base(n-1,bounds),_base(n-2,bounds))
    if diameter is None:
        raise ValueError("energy ceiling does not give a finite certified diameter")
    if lower <= short_upper and n > 2:
        record = _tier3_proposal(n,potential,U,bounds,lower,target,triangle_boxes)
        if record is not None:
            lower = target
            proofs.append(record)
        elif isinstance(potential,MorseSpec):
            for step in (100,200,325,350,550):
                intermediate = target-F(step,10000)
                if intermediate <= lower:
                    break
                record = _tier3_proposal(n,potential,U,bounds,lower,intermediate,triangle_boxes)
                if record is not None:
                    lower = intermediate
                    proofs.append(record)
                    break
    if lower <= short_upper and n > 2 and try_force_cases:
        if isinstance(potential,MorseSpec):
            if sections := _prove_projected_sections(n,potential,U,bounds,lower,target,diameter,
                                                      triangle_boxes,force_case_seconds):
                lower = target
                proofs.append({"kind":"force_cases","r":str(lower),"method":"projected",
                               "sections":sections,"max_boxes":triangle_boxes})
        else:
            cutoff = F(2,5)
            depths = (cutoff,F(3,5),F(4,5),F(9,10),F(1))
            steps = max(1, ((target-lower)*100).__ceil__())
            sections = []
            for j in range(steps):
                a,b = (lower+(target-lower)*i/steps for i in (j,j+1))
                case_data = _case_proposals(n,potential,U,bounds,a,b,cutoff,depths)
                if case_data is None or force_cases(n,potential,U,bounds,a,b,cutoff,depths,case_data,
                                                    max_boxes=4*triangle_boxes) is None:
                    break
                sections.append({"r":str(b),"records":case_data})
            if len(sections) == steps:
                lower = target
                proofs.append({"kind":"force_cases","r":str(lower),"cutoff":str(cutoff),
                               "depths":list(map(str,depths)),"sections":sections,
                               "max_boxes":4*triangle_boxes})
    kinds = ("star","virial","triangle","force_cases")
    tier = kinds.index(proofs[-1]["kind"])+1
    proofs.append({"kind":"diameter","r":str(diameter)})
    return SeparationResult(lower,diameter,tier,short_upper,*weak.bounds(),
                            tuple(json.dumps(row,separators=(",",":")) for row in proofs))


def replay_separation(d, n, potential, U, subcluster_bounds, tau, result):
    assert_no_clarabel()
    if d not in (2,3) or n < 2:
        raise ValueError("unsupported instance")
    U, tau = F(U), F(tau)
    bounds = {int(k): F(v) for k,v in subcluster_bounds.items()}
    if any(k < 0 or k >= n or v > 0 for k,v in bounds.items()):
        raise ValueError("invalid subcluster bound")
    records = tuple(map(json.loads,result.certificates))
    if len(records) < 2 or records[0]["kind"] != "star" or records[-1]["kind"] != "diameter":
        raise ValueError("missing separation premise or diameter proof")
    D = F(records[-1]["r"])
    kinds = ("star","virial","triangle","force_cases")
    lower, tier = F(0), 0
    for row in records[:-1]:
        r, kind = F(row["r"]), row["kind"]
        next_tier = kinds.index(kind)+1
        if next_tier <= tier or not lower < r < 1:
            raise ValueError("invalid separation tier or radial interval")
        if kind == "star":
            valid = _radial(potential,r) > star_budget(n,U,_base(n-1,bounds))
        elif kind == "virial":
            valid = isinstance(potential,LJSpec) and proof_energy_virial(n,U,_base(n-1,bounds),r)
        elif kind == "triangle":
            cells = interval_proof(n,potential,U,bounds,lower,r,shift=F(row["shift"]),
                                   force=F(row["force"]),mix=F(row["mix"]),max_boxes=row["max_boxes"])
            valid = cells is not None and cells == row["cells"]
        else:
            a = lower
            valid = True
            for section in row["sections"]:
                b = F(section["r"])
                if not a < b <= r:
                    valid = False
                    break
                if row.get("method") == "projected":
                    valid = _replay_projected_cases(n,potential,U,bounds,a,b,D,section["records"],
                                                    row["max_boxes"])
                else:
                    valid = force_cases(n,potential,U,bounds,a,b,F(row["cutoff"]),
                                        row["depths"],section["records"],
                                        max_boxes=row["max_boxes"]) is not None
                if not valid:
                    break
                a = b
            valid &= a == r
        if not valid:
            raise ValueError("separation proof failed exact replay")
        lower, tier = r, next_tier
    short, weak = potential.weak_edge_root_brackets(tau)
    if (D < 1 or _diameter_lower(n,potential,D,bounds) <= U or
            (lower,D,tier,short.bounds()[1],*weak.bounds()) != (
                result.r_min,result.diameter,result.tier,result.short_root_upper,
                result.weak_root_lower,result.weak_root_upper)):
        raise ValueError("separation result does not match proved bounds")
    assert_no_clarabel()
    return result


@lru_cache(maxsize=32)
def _attraction_cap(potential):
    """Upper bound of u(c)(1-u(c))/c over all c >= 1."""
    step = F(1, 2048)
    maximum = F(0)
    for i in range(2048):
        lo = 1 + step*i
        u = _radial_u(potential, Interval.rational(lo,lo+step))
        a,b = u.bounds()
        nearest = max(a,min(b,F(1,2)))
        maximum = max(maximum, nearest*(1-nearest)/lo)
    u = _radial_u(potential, Interval.rational(2)).bounds()[1]
    nearest = min(u,F(1,2))
    return max(maximum,nearest*(1-nearest)/2)


@lru_cache(maxsize=16384)
def _attraction_tail(potential, lower):
    u = _radial_u(potential,Interval.rational(max(F(1),lower))).bounds()[1]
    nearest = min(u,F(1,2))
    return nearest*(1-nearest)


def _axial_attraction(potential, lower, upper):
    # For an axial separation z and distance c>=max(1,z), use both
    # z sup(u(1-u)/c) and sup_{c>=z} u(1-u). Repulsive edges add >=0.
    rounded = F((lower*1024).__floor__(),1024)
    return min(upper*_attraction_cap(potential),_attraction_tail(potential,rounded))


@lru_cache(maxsize=16384)
def _radial_grid(potential, index):
    return _radial(potential,F(index,128))


def _projected_cluster_bound(members,potential,bounds,rlo):
    """Sum certified pair floors with arbitrary induced-subcluster bounds."""
    n = len(members)
    pairs = [[F(0)]*n for _ in members]
    for i,(a,b) in enumerate(members):
        for j,(c,d) in enumerate(members[:i]):
            lower = rlo*max(F(0),a-d,c-b)
            index = max(128,(128*lower).__floor__())
            pairs[i][j] = pairs[j][i] = _radial_grid(potential,index)
    numeric = [[(x*2**24).__floor__() for x in row] for row in pairs]
    table = [0]*(1 << n)
    for mask in range(1,1 << n):
        indices = [i for i in range(n) if mask >> i & 1]
        lower = (_base(len(indices),bounds)*2**24).__floor__()
        for i in indices:
            lower = max(lower,table[mask ^ (1 << i)]+sum(numeric[i][j] for j in indices))
        table[mask] = lower
    return F(table[-1],2**24)


def _plane_background(n,potential,bounds,rlo,rhi,dl,dr):
    dl_lo = max((lo for lo,_ in dl),default=F(0))
    dr_lo = max((lo for lo,_ in dr),default=F(0))
    distance = rlo*(1+dl_lo+dr_lo) if dl and dr else F(0)
    diameter = F((distance*128).__floor__(),128)
    body = ((F(0),F(1)),)*(n-2-len(dl)-len(dr))
    background = (*((-hi,-lo) for lo,hi in dl),*body,
                  *((1+lo,1+hi) for lo,hi in dr))
    bg = _projected_cluster_bound(background,potential,bounds,rlo)
    drop_a = _projected_cluster_bound((*background,(F(1),F(1))),potential,bounds,rlo)
    drop_b = _projected_cluster_bound((*background,(F(0),F(0))),potential,bounds,rlo)
    if diameter > 2 and n >= 4:
        bg = max(bg,_diameter_lower(n-2,potential,diameter,bounds))
        drop = _diameter_lower(n-1,potential,diameter,bounds)
        drop_a,drop_b = max(drop_a,drop),max(drop_b,drop)
    cross = left_cost = right_cost = F(0)
    for a,b in dl:
        for c,d in dr:
            cost = _axial_attraction(potential,rlo*(1+a+c),rhi*(1+b+d))
            cross += cost
            left_cost += b*cost
            right_cost += d*cost
    cap = rhi*_attraction_cap(potential)
    for i,(a,b) in enumerate(dl):
        for c,d in dl[:i]:
            left_cost += cap*max(abs(b-c),abs(d-a))**2
    for i,(a,b) in enumerate(dr):
        for c,d in dr[:i]:
            right_cost += cap*max(abs(b-c),abs(d-a))**2
    return bg,(drop_a+drop_b)/2,cross,left_cost,right_cost


def _plane_profiles(n,dl,dr):
    profiles = []
    center = n-2-len(dl)-len(dr)
    if center:
        profiles.append((0,F(0),F(0),center))
    for side,intervals in ((-1,dl),(1,dr)):
        for a,b in sorted(set(intervals)):
            profiles.append((side,a,b,intervals.count((a,b))))
    return tuple(profiles)


def _profile_taylor(potential,k,mix,rates,orientation,cell,dl,dr,core_count):
    """Use a centered interval derivative bound for a near-contact cell."""
    wl,wr,pl,pr,ramp,extl,extr,_ = rates
    near_rate,far_rate,mirrored = orientation

    def scalar(value):
        return Jet(Interval.rational(value),{})

    one,two = scalar(1),scalar(2)
    rho = scalar(potential.rho)
    cap = _attraction_cap(potential)

    def value(args, choices=None):
        r,x,h = args
        z = (x.square()+one-h.scale(2)).sqrt()
        u0,ua,ub = ((rho*(one-v)).exp() for v in (r,r*x,r*z))
        q = scalar(1-mix/2)
        f = (u0*(u0-two)+scalar(wl+wr+pl+pr+ramp)*u0*(u0-one))*scalar(F(1,k))
        near,far = scalar(near_rate),scalar(far_rate)
        if core_count:
            near = near+scalar(ramp)*h
            far = far+scalar(ramp)*(one-h)
        else:
            extra = scalar(extr if mirrored else extl)
            near,far = near+extra*h,far-extra*h
        f = f+q*ua*(ua-two)+near*h*x.reciprocal()*ua*(ua-one)
        f = f+q*ub*(ub-two)+far*(one-h)*z.reciprocal()*ub*(ub-one)
        if not core_count:
            return f,()
        f = f-scalar(ramp*cell[0][1]*cap*core_count)*(h-scalar(F(1,2))).square()
        pos = one-h if mirrored else h
        terms = [(scalar(weight+extra*hi)+scalar(ramp)*start,start,lo,hi)
                 for weight,extra,start,intervals in ((pl,extl,pos,dl),(pr,extr,one-pos,dr))
                 if weight or ramp or extra for lo,hi in intervals]
        modes = []
        for i,(weight,start,lo,hi) in enumerate(terms):
            if choices is None:
                za,zb = (r*(start+scalar(lo))).value.bounds()[0], (r*(start+scalar(hi))).value.bounds()[1]
                tail = _attraction_tail(potential,F((za*1024).__floor__(),1024))
                branch = "linear" if zb*cap <= tail else "tail" if tail < F(1,4) else "constant"
            else:
                branch = choices[i]
            modes.append(branch)
            if branch == "linear":
                g = r*(start+scalar(hi))*scalar(cap)
            elif branch == "tail":
                g0 = (rho*(one-r*(start+scalar(lo)))).exp()
                g = g0*(one-g0)
            else:
                g = scalar(F(1,4))
            f = f-weight*g
        return f,tuple(modes)

    box = tuple(Jet(Interval.rational(a,b),{i:Interval.rational(1)})
                for i,(a,b) in enumerate(cell))
    derivative,choices = value(box)
    points = []
    for i,(a,b) in enumerate(cell):
        g = derivative.derivatives.get(i,Interval(0,0))
        points.append(a if g.lo >= 0 else b if g.hi <= 0 else (a+b)/2)
    center,_ = value(tuple(map(scalar,points)),choices)
    remainder = center.value
    for i,((a,b),point) in enumerate(zip(cell,points)):
        g = derivative.derivatives.get(i,Interval(0,0))
        remainder = remainder + g*Interval.rational(a-point,b-point)
    return remainder.bounds()[0]


def _projected_interval(potential,n,rlo,rhi,D,rate,profile,dl,dr,target,max_boxes):
    """Bound one triangle and its force across the two endpoint planes."""
    wl,wr,pl,pr,ramp,extl,extr,mix = rate
    side,dep_lo,dep_hi,count = profile
    k = n-2
    orientations = ((wl+pl,wr+pr,0),(wr+pr,wl+pl,1)) if side == 0 else (
        ((wl,wr+pl+pr+ramp,0),) if side < 0 else ((wr,wl+pl+pr+ramp,1),))
    mix_weight = 1-mix/2
    h_limit = (-dep_hi,-dep_lo) if side else (F(0),F(1,2))
    stack = [(rlo,rhi,F(1),D/rlo,*h_limit,0)]
    checked = 0
    while stack:
        a,b,c,d,e,f,level = stack.pop()
        hlo,hhi = max(e,-d),f
        xlo = max(c,-hhi)
        max_squared = (D/a)**2-1+2*hhi
        if hlo > hhi or max_squared < xlo*xlo or xlo > d:
            continue
        xhi = min(d,Interval.rational(max_squared).sqrt().bounds()[1])
        hlo = max(hlo,(xlo*xlo+1-(D/a)**2)/2)
        r = Interval.rational(a,b)
        x = Interval.rational(xlo,xhi)
        h = Interval.rational(hlo,hhi)
        z = (x.square()+1-2*h).sqrt()
        near,far = r*x,r*z
        dlo,dhi = far.bounds()
        if dlo > D:
            continue
        if dhi > D:
            far = Interval.rational(dlo,D)
        unear,ufar = _radial_u(potential,near),_radial_u(potential,far)
        central = _profile_min(F(1),wl+wr+pl+pr+ramp,_radial_u(potential,r))/k

        def edge_energy(u,coefficient):
            lo,hi = u.bounds()
            cmin,cmax = coefficient.bounds()
            lower = None
            if lo <= 1:
                lower = _quadratic_min(mix_weight+cmax,-2*mix_weight-cmax,lo,min(hi,F(1)))
            if hi >= 1:
                rep = _quadratic_min(mix_weight+cmin,-2*mix_weight-cmin,max(lo,F(1)),hi)
                lower = rep if lower is None else min(lower,rep)
            return lower

        lower = None
        for coeff_near,coeff_far,mirrored in orientations:
            near,far = coeff_near,coeff_far
            if side == 0:
                near,far = near+ramp*h,far+ramp*(1-h)
            else:
                extra = extl if side < 0 else extr
                near,far = near+extra*h,far-extra*h
            val = central + edge_energy(unear,near*_clip(h/x,-1,1))
            val += edge_energy(ufar,far*_clip((1-h)/z,-1,1))
            if side == 0:
                h0,h1 = (1-hhi,1-hlo) if mirrored else (hlo,hhi)
                val -= sum((pl+ramp*h1+extl*w)*_axial_attraction(potential,a*(h0+q),b*(h1+w))
                           for q,w in dl)
                val -= sum((pr+ramp*(1-h0)+extr*w)*_axial_attraction(potential,a*(1-h1+q),b*(1-h0+w))
                           for q,w in dr)
                val -= ramp*b*_attraction_cap(potential)*count*(F(1,2)-hlo)**2
            if val <= target and max(xhi-xlo,hhi-hlo) < F(1,10):
                try:
                    taylor = _profile_taylor(potential,k,mix,rate,
                                              (coeff_near,coeff_far,mirrored),
                                              ((a,b),(xlo,xhi),(hlo,hhi)),
                                              dl,dr,count if side == 0 else 0)
                    val = max(val,taylor)
                except ValueError:
                    pass
            lower = val if lower is None else min(lower,val)
        checked += 1
        if lower > target:
            continue
        if checked >= max_boxes or level >= 42:
            return None
        axis = max(range(3),key=(4*(b-a),d-c,f-e).__getitem__)
        endpoints = [[a,b],[c,d],[e,f]]
        lo,hi = endpoints[axis]
        mid = (lo+hi)/2
        for lo,hi in ((lo,mid),(mid,hi)):
            endpoints[axis] = [lo,hi]
            stack.append((*endpoints[0],*endpoints[1],*endpoints[2],level+1))
    return checked


def _plane_validate(n,potential,U,bounds,rlo,rhi,D,dl,dr,proof,budget):
    rates = tuple(map(F,proof["rates"]))
    wl,wr,pl,pr,ramp,extl,extr,mix = rates
    if min(pl,pr,ramp) < 0 or not 0 <= mix <= 1:
        raise ValueError("invalid projected force inequality")
    bg,drop,cross,left_cost,right_cost = _plane_background(n,potential,bounds,rlo,rhi,dl,dr)
    lower = ((1-mix)*bg+mix*drop-(pl+pr+ramp)*cross-extl*left_cost-extr*right_cost)
    profiles = _plane_profiles(n,dl,dr)
    for profile,target in zip(profiles,proof["thresholds"],strict=True):
        target = F(target)
        if _projected_interval(potential,n,rlo,rhi,D,rates,profile,dl,dr,target,budget) is None:
            return False
        lower += profile[-1]*target
    return lower > U


class _ProjectedProposal:
    """Numerical multipliers for opposed endpoint-plane force identities."""

    def __init__(self,n,potential,U,bounds,rlo,rhi,D):
        import numpy as np

        self.n,self.potential,self.U,self.bounds = n,potential,U,bounds
        self.rlo,self.rhi = rlo,rhi
        self.r = np.asarray([float(rlo),float((rlo+rhi)/2),float(rhi)])[:,None,None]
        self.grid = np.linspace(0,1,129)[None,:,None]
        self.u = lambda r: np.exp(float(potential.rho)*(1-r))
        self.y = self.u(self.r)
        self.D = float(D)
        self.cap = float(_attraction_cap(potential))

    def _profile_samples(self,side,lo,hi):
        import numpy as np

        radius = self.r
        h = np.linspace(-float(hi),-float(lo),21) if side else np.linspace(0,.5,43)
        h = h[None,None,:]
        start = np.maximum(1,-h)
        end = np.sqrt(np.maximum(0,(self.D/radius)**2-1+2*h))
        x = start+self.grid*np.maximum(0,end-start)
        z = np.sqrt(x*x+1-2*h)
        a,b,y = self.u(radius*x),self.u(radius*z),self.y
        v = lambda u:u*(u-2)
        central = y*(y-1)/(self.n-2)
        base = v(y)/(self.n-2)+v(a)+v(b)
        valid = (radius*z<=self.D+1e-8) & (h>=-x)
        mix = np.broadcast_to(-(v(a)+v(b))/2,base.shape)[valid]
        fa = np.broadcast_to(central+h*a*(a-1)/x,base.shape)[valid]
        fb = (central+(1-h)*b*(b-1)/z)[valid]
        center = np.broadcast_to(central,base.shape)[valid]
        return base[valid],mix,fa,fb,np.broadcast_to(h,base.shape)[valid],center

    def _attraction(self,position,depths,*,weighted=False):
        import numpy as np

        out = np.zeros(len(position))
        for lo,hi in depths:
            upper = float(self.rhi)*(position+float(hi))
            lower = float(self.rlo)*(position+float(lo))
            u = np.minimum(.5,self.u(np.maximum(1.,lower)))
            out += np.minimum(upper*self.cap,u*(1-u))*(float(hi) if weighted else 1)
        return out

    def propose(self,dl,dr):
        import numpy as np
        from scipy.optimize import linprog

        bg,drop,cross,left_cost,right_cost = _plane_background(
            self.n,self.potential,self.bounds,self.rlo,self.rhi,dl,dr)
        profiles = _plane_profiles(self.n,dl,dr)
        source = []
        # Include a neighboring grid cell at narrow profile boundaries to
        # avoid optimistic proposals based on very few sample triangles.
        for i,(side,a,b,count) in enumerate(profiles):
            base,mix,fa,fb,h,central = self._profile_samples(side,a,b)
            if not len(base):
                return None
            if side == 0:
                for f1,f2,pos in ((fa,fb,h),(fb,fa,1-h)):
                    a_force,b_force = f1-self._attraction(pos,dl),f2-self._attraction(1-pos,dr)
                    ramp = (pos*a_force+(1-pos)*b_force -
                            float(self.rhi)*self.cap*count*(pos-.5)**2)
                    l_force = -self._attraction(pos,dl,weighted=True)
                    r_force = -self._attraction(1-pos,dr,weighted=True)
                    source.append((i,base,np.stack((f1,f2,a_force,b_force,ramp,l_force,r_force,mix),axis=1)))
            else:
                cols = (fa,fb,fb,fb) if side < 0 else (fb,fa,fb,fb)
                extra,zero = h*(fa-fb),np.zeros(len(h))
                flex = (extra,zero) if side < 0 else (zero,extra)
                source.append((i,base,np.stack((*cols,fb,*flex,mix),axis=1)))
        c = [0,0,float(cross),float(cross),float(cross),float(left_cost),float(right_cost),
             float(bg-drop),*[-p[-1] for p in profiles]]
        rates = np.array([1.,1.,.1,.1,.25,.25,.25,.5])
        seen, A, b = set(),[],[]
        result = None
        for _ in range(65):
            added = False
            for si,(i,base,cols) in enumerate(source):
                j = int(np.argmin(base+np.einsum("ij,j->i",cols,rates)))
                if (si,j) in seen:
                    continue
                seen.add((si,j))
                line = [-a for a in cols[j]] + [0.]*len(profiles)
                line[8+i] = 1.
                A.append(line)
                b.append(base[j])
                added = True
            if not added:
                break
            result = linprog(c,A_ub=A,b_ub=b,bounds=[(-8,8),(-8,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,1),
                                                    *[(None,None)]*len(profiles)],method="highs")
            if not result.success:
                return None
            rates = result.x[:8]
        lower = float(bg)-result.fun
        if lower <= float(self.U):
            return None
        margin = (lower-float(self.U))*0.8/(self.n-2)
        return {"rates":[str(F(round(float(x)*16384),16384)) for x in rates],
                "thresholds":[str(F(int(np.floor((a-margin)*16384)),16384))
                              for a in result.x[8:]]}


def _tighten_depths(depths):
    if not depths:
        return ()
    lows = tuple(max(a for a,_ in depths[i:]) for i in range(len(depths)))
    highs = tuple(min(b for _,b in depths[:i+1]) for i in range(len(depths)))
    return tuple(zip(lows,highs))


def _depth_split(dl,dr,mid=None):
    widths = [b-a for a,b in (*dl,*dr)]
    if not widths or max(widths) <= 0:
        return None
    axis = max(range(len(widths)),key=lambda j:(widths[j],-j))
    lo,hi = (*dl,*dr)[axis]
    cut = (lo+hi)/2 if mid is None else F(mid)
    if not lo < cut < hi:
        raise ValueError("invalid case split")
    first,second = [*dl,*dr],[*dl,*dr]
    first[axis],second[axis] = (lo,cut),(cut,hi)
    length = len(dl)
    return cut,((_tighten_depths(row[:length]),_tighten_depths(row[length:]))
                for row in (second,first))


def _impossible_depths(dl,dr,limit):
    return (any(a>b for a,b in (*dl,*dr)) or
            bool(dl and dr and dl[0][0]+dr[0][0]>limit))


def _projected_cases(n,potential,U,bounds,rlo,rhi,D,*,budget=2000,max_depth=18,diagnostics=None,
                     deadline=None):
    # Normalize the AB axis so the endpoints are 0 and 1. Outside
    # vertices have ordered depths on each side. Positive multipliers
    # use distinct monotone displacements: step functions at 0 and 1,
    # the clipped coordinate, and the two exterior linear functions.
    # Each projected stationarity identity sums to zero.
    proposed = _ProjectedProposal(n,potential,U,bounds,rlo,rhi,D)
    blocks = []
    limit = D/rlo-1
    cutoff = F((limit*128).__ceil__(),128)
    for left in range(n-1):
        for right in range(min(left,n-2-left)+1):
            stack = [(((F(0),cutoff),)*left,((F(0),cutoff),)*right,0)]
            records = []
            while stack:
                if deadline is not None and monotonic() >= deadline:
                    return None
                dl,dr,depth = stack.pop()
                if _impossible_depths(dl,dr,limit):
                    records.append({"empty":True})
                    continue
                proof = proposed.propose(dl,dr)
                if proof is not None and _plane_validate(n,potential,U,bounds,rlo,rhi,D,dl,dr,proof,budget):
                    records.append(proof)
                    continue
                if depth >= max_depth or not (split := _depth_split(dl,dr)):
                    if diagnostics is not None:
                        diagnostics.append((dl,dr,proof))
                    return None
                mid,children = split
                records.append({"split":str(mid)})
                stack.extend((l,r,depth+1) for l,r in children)
            blocks.append(records)
    return blocks


def _replay_projected_cases(n,potential,U,bounds,rlo,rhi,D,blocks,budget):
    if not isinstance(potential,MorseSpec) or _diameter_lower(n,potential,D,bounds) <= U:
        raise ValueError("projected force requires a verified Morse diameter")
    counts = [(l,r) for l in range(n-1) for r in range(min(l,n-2-l)+1)]
    limit = D/rlo-1
    cutoff = F((limit*128).__ceil__(),128)
    for (left,right),records in zip(counts,blocks,strict=True):
        stack = [(((F(0),cutoff),)*left,((F(0),cutoff),)*right)]
        for row in records:
            if not stack:
                return False
            dl,dr = stack.pop()
            if row.get("empty") is True:
                if not _impossible_depths(dl,dr,limit):
                    return False
            elif "split" in row:
                _,children = _depth_split(dl,dr,F(row["split"]))
                stack.extend(children)
            elif not _plane_validate(n,potential,U,bounds,rlo,rhi,D,dl,dr,row,budget):
                return False
        if stack:
            return False
    return True



def _prove_projected_sections(n,potential,U,bounds,rlo,rhi,D,budget,seconds):
    # Attempt the broad interval first when its relative width is small.
    # Otherwise start at the target boundary and widen successive sections.
    deadline = monotonic()+seconds if seconds is not None else None
    done = []
    hi = rhi
    width = min(hi-rlo,F(1,200)) if hi-rlo > F(1,25) else hi-rlo
    while hi > rlo:
        if deadline is not None and monotonic() >= deadline:
            return None
        lo = max(rlo,hi-width)
        result = _projected_cases(n,potential,U,bounds,lo,hi,D,budget=budget,
                                  max_depth=18,deadline=deadline)
        if result is not None:
            done.append((hi,result))
            hi = lo
            width *= 2
        elif width > F(1,2000):
            width /= 2
        else:
            return None
    return [{"r":str(hi),"records":result} for hi,result in reversed(done)]
