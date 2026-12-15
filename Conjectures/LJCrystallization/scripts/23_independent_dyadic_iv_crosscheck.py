#!/usr/bin/env python3
"""Independent numerical hypotheses of the physical mod-36 (12,6) certificate.

Every interval endpoint is an integer in units of 2^-200. Fractions are used
for exact rational inputs and series. Binary floats occur only in reading the
old JSON's display precision, timing, and human-readable progress messages.
Run directly with python3 -B. The reference JSON is opened after the proof.
"""
import json
import math
import os
import re
from pathlib import Path
import time
from decimal import Decimal
from fractions import Fraction as F

STARTED_NS = time.monotonic_ns()
P = 200
S = 1 << P
RESULTS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")


def ceildiv(a, b):
    return -((-a) // b)


class DIv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        if lo > hi:
            raise ArithmeticError("empty interval")
        self.lo, self.hi = lo, hi

    def __add__(self, other):
        if isinstance(other, int):
            return DIv(self.lo + other*S, self.hi + other*S)
        if not isinstance(other, DIv):
            return NotImplemented
        return DIv(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return DIv(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            a, b = self.lo*other, self.hi*other
            return DIv(min(a, b), max(a, b))
        if not isinstance(other, DIv):
            return NotImplemented
        v = (self.lo*other.lo, self.lo*other.hi, self.hi*other.lo, self.hi*other.hi)
        return DIv(min(v) >> P, -((-max(v)) >> P))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, int):
            if other < 0:
                return (-self) / (-other)
            return DIv(self.lo // other, ceildiv(self.hi, other))
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("interval denominator contains zero")
        pairs = [(a << P, b) for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return DIv(min(a//b for a, b in pairs), max(ceildiv(a, b) for a, b in pairs))

    def __rtruediv__(self, other):
        return q(other) / self

    def __abs__(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return DIv(0, max(-self.lo, self.hi))

    def __pow__(self, n):
        if not isinstance(n, int):
            raise TypeError("integer exponent required")
        if n < 0:
            return 1 / (self**(-n))
        if n == 0:
            return ONE
        x = self if n % 2 else abs(self)
        scale = S**(n-1)
        return DIv(x.lo**n // scale, ceildiv(x.hi**n, scale))

    def sqrt(self):
        l, h = math.isqrt(self.lo << P), math.isqrt(self.hi << P)
        return DIv(l, h + (h*h < self.hi << P))

    def mid(self):
        return point((self.lo + self.hi)//2)

    def widen(self, ulps):
        return DIv(self.lo - ulps, self.hi + ulps)


def point(i):
    return DIv(i, i)


def q(a, b=1):
    if isinstance(a, int):
        return DIv(a*S//b, ceildiv(a*S, b))
    r = F(a)/b
    return q(r.numerator, r.denominator)


ZERO, ONE = q(0), q(1)


def hull(a, b):
    return DIv(min(a.lo, b.lo), max(a.hi, b.hi))


def vmax(xs):
    xs = list(xs)
    return DIv(max(x.lo for x in xs), max(x.hi for x in xs))


def vmin(xs):
    xs = list(xs)
    return DIv(min(x.lo for x in xs), min(x.hi for x in xs))


def overlap(a, b):
    return max(a.lo, b.lo) <= min(a.hi, b.hi)


def atan_recip(d):
    # The alternating arctangent series is bracketed by adjacent sums.
    v = F(0)
    for k in range(P):
        term = F((-1)**k, (2*k+1)*d**(2*k+1))
        if abs(term)*S < 1:
            return hull(q(v), q(v+term))
        v += term
    raise ArithmeticError("arctangent did not converge")


PI = 16*atan_recip(5) - 4*atan_recip(239)


def exp_point(i):
    if not i:
        return ONE
    shifts = max(0, abs(i).bit_length() - P + 4)
    y = point(i)/(1 << shifts)  # |y| <= 1/8
    term = total = ONE
    for k in range(1, P):
        term = term*y/k
        if abs(term).hi <= 2:
            # The absolute tail, starting at term k, is less than 2 |term k|.
            total = total.widen(2*abs(term).hi)
            break
        total += term
    else:
        raise ArithmeticError("exponential did not converge")
    for _ in range(shifts):
        total = total**2
    return total


def exp(x):
    if x.lo == x.hi:
        return exp_point(x.lo)
    return DIv(exp_point(x.lo).lo, exp_point(x.hi).hi)


def log_series(y):
    t = (y-1)/(y+1)
    t2 = t**2
    assert t2.hi < S//4
    power = t
    total = ZERO
    for k in range(P):
        term = power/(2*k+1)
        if abs(term).hi <= 2:
            # The omitted absolute tail in 2 atanh(t) is <= 2 |term|/(1-t^2).
            return (2*total).widen(3*abs(term).hi)
        total += term
        power *= t2
    raise ArithmeticError("logarithm did not converge")


LN2 = log_series(q(2))


def log_point(i):
    if i <= 0:
        raise ValueError("log domain")
    k = i.bit_length()-1-P
    y = point(i)/(1 << k) if k >= 0 else point(i << -k)
    return k*LN2 + log_series(y)


def log(x):
    return DIv(log_point(x.lo).lo, log_point(x.hi).hi)


def sincos(x):
    # Reduce the midpoint modulo four quadrants. A Lipschitz bound covers
    # argument width and uncertainty in quadrant reduction, also at extrema.
    mid = x.mid()
    k = (2*mid.lo + PI.mid().lo//2)//PI.mid().lo
    r = x - (PI*k)/2
    c = r.mid()
    rad = max(c.lo-r.lo, r.hi-c.lo)
    if rad >= 2*S or abs(c).hi > S:
        return DIv(-S, S), DIv(-S, S)
    y = -(c**2)
    sn = st = c
    cs = ct = ONE
    for n in range(1, P):
        st = st*y/((2*n)*(2*n+1))
        ct = ct*y/((2*n-1)*(2*n))
        if max(abs(st).hi, abs(ct).hi) <= 2:
            sn = hull(sn, sn+st).widen(rad)
            cs = hull(cs, cs+ct).widen(rad)
            break
        sn += st
        cs += ct
    else:
        raise ArithmeticError("trigonometric series did not converge")
    sn = DIv(max(-S, sn.lo), min(S, sn.hi))
    cs = DIv(max(-S, cs.lo), min(S, cs.hi))
    return ((sn, cs), (cs, -sn), (-sn, -cs), (-cs, sn))[k % 4]


class CDIv:
    __slots__ = ("re", "im")

    def __init__(self, re, im=ZERO):
        self.re, self.im = re, im

    def __neg__(self):
        return CDIv(-self.re, -self.im)

    def __add__(self, z):
        if isinstance(z, int) and z == 0:
            return self
        return CDIv(self.re+z.re, self.im+z.im)

    __radd__ = __add__

    def __mul__(self, z):
        if isinstance(z, CDIv):
            return CDIv(self.re*z.re-self.im*z.im, self.re*z.im+self.im*z.re)
        return CDIv(self.re*z, self.im*z)

    __rmul__ = __mul__

    def __abs__(self):
        return (self.re**2+self.im**2).sqrt()


def cis(x):
    sn, cs = sincos(x)
    return CDIv(cs, sn)


def cexp(z, s):
    return cis(z.im*s)*exp(z.re*s)


def bernoulli(n):
    values = [F(1)]
    for j in range(1, n+1):
        values.append(-sum(math.comb(j+1, k)*b for k, b in enumerate(values))/(j+1))
    return values


def arithmetic_constants():
    # EM tail bracketing follows by integrating the partial fractions of
    # coth(u/2): expanding each 1/(u^2+4*pi^2*j^2) has a signed geometric
    # remainder. The Laplace weight for (3n+a)^-6 is positive.
    m, p = 128, 22
    bern = bernoulli(2*p)

    def progression(a):
        d = 3*m+a
        v = sum(F(1, (3*j+a)**6) for j in range(m)) + F(1, 15*d**5) + F(1, 2*d**6)
        for k in range(1, p+1):
            term = bern[2*k]*F(math.factorial(4+2*k)*3**(2*k-1),
                               120*math.factorial(2*k)*d**(5+2*k))
            v += term
        return hull(q(v), q(v-term))

    l6 = progression(1)-progression(2)
    # The digamma EM remainder at positive m has the first omitted sign
    # and at most its magnitude (DLMF 5.11.2 and 5.11(ii)).
    v = sum(F(1, j) for j in range(1, m)) + F(1, 2*m)
    for k in range(1, p+1):
        term = bern[2*k]/(2*k*m**(2*k))
        v += term
    gamma = hull(q(v), q(v-term)) - log(q(m))
    term = lambda k: F(5*(-1)**(k-1), 2*k**3*math.comb(2*k, k))
    v = sum(term(k) for k in range(1, 91))
    z3 = hull(q(v), q(v+term(91)))
    z6, l3 = PI**6/945, 4*PI**3/(81*q(3).sqrt())
    Z6, Z12 = 6*z3*l3, 6*z6*l6
    a = exp(log(Z12/Z6)/6)
    ell2 = B_GEOM*a**2
    return (dict(Z6=Z6, Z12=Z12, a_star=a, ell2=ell2, e_tri=-Z6**2/(2*Z12),
                 C_pos=PI**6/(120*ell2**6), C_neg=PI**3/ell2**3),
            dict(pi=PI, gamma=gamma, zeta3=z3, zeta6=z6, L3=l3, L6=l6))


RES = (0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31)
FIN = RES[1:11]
LOCAL = (0,) + FIN
TAIL = tuple(n if n > FIN[-1] else n+36 for n in RES)
B_GEOM, FOUR_THIRDS = q(3).sqrt()/2, q(4, 3)
H, h = q(27, 50), q(17, 50)
KAPPA, C_SCALE = PI/36, PI/B_GEOM
CABS_RATIONAL = F(116604, 10**6)
C0, CABS = q(12471189, 10**6), q(CABS_RATIONAL)
TIMES = [q(j, 18) for j in range(16)]
LEVELS = ("0", "1", "2", "12", "14.5", "23")


def stieltjes_scaled(n, x):
    """exp(x) E_n(x), DLMF 8.19.17, lower/upper adjacent convergents.

    After an even number 2m of partial denominators, the next positive
    numerator m lies over x + a positive tail. Enclosing its contribution
    by [0,m/x] evaluates both C_2m and C_(2m+1) in one backwards pass.
    """
    m = 64
    tail = hull(ZERO, m/x)
    for j in range(m-1, -1, -1):
        odd = (n+j)/(1+tail)
        if j:
            tail = j/(x+odd)
    return 1/(x+odd)


class ShortRange:
    """Weighted Laplace jets with the common exponential factored out.

    At large nodes e^-x alone can underflow the fixed grid. Evaluating
    exp((pi*k-c)*s) times the scaled moments keeps the required accuracy.
    """

    def __init__(self, const, gamma):
        self.cp, self.cn = const["C_pos"], const["C_neg"]
        self.gamma = gamma
        self.cache = {}

    def scaled_E(self, i):
        if i in self.cache:
            return self.cache[i]
        x = point(i)
        if not i:
            es = [None, None] + [1/q(n-1) for n in range(2, 7)]
        elif i > 20*S:
            es = [None]+[stieltjes_scaled(n, x) for n in range(1, 7)]
        else:
            # E1(x) = -gamma-log x - sum (-x)^k/(k*k!).
            v = -self.gamma - log(x)
            term = ONE
            for k in range(1, P*2):
                term = term*(-x)/k
                add = term/k
                if k > 20 and abs(add).hi <= 2:
                    v = hull(v, v-add)
                    break
                v -= add
            else:
                raise ArithmeticError("E1 did not converge")
            es = [None, exp(x)*v]
            # Integration by parts propagates this bracketed power series
            # to every higher integer order: n E_(n+1) = exp(-x) - x E_n.
            for n in range(1, 6):
                es.append((1-x*es[n])/n)
        self.cache[i] = es
        return es

    def expint(self, n, x, scaled=False):
        if not 1 <= n <= 6 or x.lo < 0 or (x.lo == 0 and n == 1):
            raise ValueError("E_n requires n=1..6, x>=0 and x>0 for n=1")
        # Scaled E_n = integral_0^inf exp(-xy)/(1+y)^n dy decreases in x.
        lo, hi = self.scaled_E(x.hi)[n], self.scaled_E(x.lo)[n]
        v = DIv(max(0, lo.lo), hi.hi)
        return v if scaled else exp(-x)*v

    def moments(self, s, order):
        x = C_SCALE*s
        es = {n: self.expint(n, x, scaled=True) for n in range(max(1, 3-order), 7)}
        vs = []
        if x.lo > 0:
            vs.append(1/x)
            for n in range(1, 6+order):
                vs.append((1+n*vs[-1])/x)
        return vs, es

    def jets(self, s, k, order):
        if s.lo < 0 or (s.lo == 0 and order >= 2):
            raise ValueError("nonnegative argument required; second jet is singular at zero")
        vs, es = self.moments(s, min(order, 2))
        ph, weight = PI*k, exp((PI*k-C_SCALE)*s)
        def jet(a, start, step):
            return [weight*sum(math.comb(r, j)*ph**(r-j)*(-C_SCALE)**j*
                               (self.cp*a[start+step*j]-self.cn*a[start-3+step*j]) for j in range(r+1))
                    for r in range(order+1)]
        return jet(vs, 5, 1) if vs else None, jet(es, 6, -1)

    def absolute_targets(self, n, Q, D):
        # Positive first-moment majorants for ALL later periods. Translation
        # by 36 multiplies each integrand by <= exp(-36*(c-pi*h)).
        s = q(n)
        vs, es = self.moments(s, 1)
        w = exp((PI*h-C_SCALE)*s)
        bounds = []
        for a, j, k in ((vs, 5, 1), (es, 6, -1)):
            a0 = self.cp*a[j]+self.cn*a[j-3]
            a1 = self.cp*a[j+k]+self.cn*a[j-3+k]
            bounds.append(w*((1+abs(D)+PI*h)*a0+C_SCALE*a1)/Q)
        return sum(bounds)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def atomic_data():
    roots = [cis(2*KAPPA*k) for k in range(36)]
    poly = {0: CDIv(ONE)}
    for a in RES:
        updated = {}
        for j, z in poly.items():
            for shift, v in ((-1, -roots[a]), (0, 2), (1, -roots[-a])):
                d = j+shift
                updated[d] = updated.get(d, 0)+z*v
        poly = updated

    Q, D = {}, {}
    for n in RES:
        Q[n], D[n] = 4*KAPPA**2, ZERO
        for a in RES:
            if a != n:
                sn, cs = sincos(KAPPA*(n-a))
                Q[n] *= (2*sn)**2
                D[n] += 2*KAPPA*cs/sn
        assert Q[n].lo > 0

    V = [poly[j]*(1 if j == 0 else 2) for j in range(16)]
    columns = {}
    for n in RES:
        cc, cd = [], []
        for j in range(16):
            b = 1 if j == 0 else 2
            terms = [poly[l]*roots[((l-j)*n)%36] for l in range(j+1, 16)]
            cc.append(sum((z*(i+1) for i, z in enumerate(terms)), CDIv(ZERO))*(-4*b*KAPPA**2))
            cd.append((poly[j]+2*sum(terms, CDIv(ZERO)))*CDIv(ZERO, b*KAPPA))
        columns[n] = (cc, cd)
    wc, wd = [ZERO], [ZERO]
    for j in range(1, 16):
        mags = [abs(poly[l]) for l in range(j, 16)]
        wc.append((2*KAPPA)**2*sum((2*i+1)*v for i, v in enumerate(mags)))
        wd.append(4*KAPPA*sum(mags))
    return poly, Q, D, V, columns, wc, wd


def waves(k, v):
    result = []
    for t in TIMES:
        den = k**2+t**2
        X = FOUR_THIRDS/den
        lam = CDIv(k/(B_GEOM*den), t/(B_GEOM*den))
        za = CDIv(-PI*(k-v), PI*t)
        zb = CDIv(-PI*(k*X-v), -PI*t*X)
        result.append((za, zb, lam))
    return result


def norms_and_curvature(Q, D, V, columns, wc, wd):
    mats = [[abs(z) for z in col] for n in LOCAL for col in columns[n]]
    mag_v = [abs(z) for z in V]
    high, low = waves(H, h), waves(h, h)
    def psi(ws, nodes, periodic):
        result = []
        for _, z, lam in ws:
            assert z.re.hi < 0
            per = sum((1+abs(D[n%36])+abs(z))*exp(z.re*n)/Q[n%36] for n in nodes)
            result.append(abs(lam)*per/(1-exp(36*z.re) if periodic else ONE))
        return result
    f, t, t0 = psi(waves(h, H), FIN, False), psi(high, TAIL, True), psi(low, TAIL, True)
    ph = PI*(H-h)
    norms = dict(norm_B=vmax(dot(f, col) for col in (wc, wd)),
                 norm_C=vmax(dot(t, col) for col in mats),
                 norm_A=(1+ph)/(exp(36*ph)-1),
                 norm_D=vmax(dot(t0, col) for col in (wc, wd)),
                 norm_KTV=dot(t0, mag_v), norm_W=vmax(sum(col) for col in (wc, wd)))
    env = {}
    for key in LEVELS:
        s = q(key)
        a = [abs(z)**2*exp(z.re*s) for z, _, _ in high]
        b = [abs(z)**2*abs(lam)*exp(z.re*s) for _, z, lam in high]
        l = (vmax(dot(a, col) for col in mats)+vmax(dot(b, col) for col in mats))/2
        hat = [abs(z)**2*abs(lam)*exp(z.re*s) for _, z, lam in low]
        # As a function of X=4/(3*(h^2+t^2)), the transformed factor
        # (const+positive*X)*sqrt(X)*exp(-pi*h*s*X) is increasing at s=0.
        # For s>=1 its logarithmic derivative <= 3/(2X)-pi*h*s < 0.
        if s.lo:
            xmin = FOUR_THIRDS/(h**2+TIMES[-1]**2)
            assert (2*xmin*PI*h*s-3).lo > 0
        tail = norms["norm_W"]*((PI*TIMES[-1])**2+hat[-1 if s.lo else 0])/2
        env[key] = dict(L=l, Vhat=dot(hat, mag_v)/2, T=tail)
    return norms, env


def collocation(Q, D, V, columns):
    def project(cols, k):
        # Build the two Fourier functionals at each shell once for all columns.
        ws = waves(k, H)
        rows = []
        for n in FIN:
            vals = [lam*cexp(z, q(n)) for _, z, lam in ws]
            ders = [v*CDIv(D[n]-z.re, -z.im) for v, (_, z, _) in zip(vals, ws)]
            for weights, sign in ((vals, -1), (ders, 1)):
                rows.append([sum((v*a).re for v, a in zip(weights, col))*sign/Q[n] for col in cols])
        return rows
    mat = project([col for n in FIN for col in columns[n]], H)
    origin = project(columns[0], H)
    v = project([V], h)
    return mat, [a+b for a, b in zip(origin, v)]


def matrix_norm(mat):
    return vmax(sum(abs(x) for x in col) for col in zip(*mat))


def solve_mode(R, sign, rhs):
    n = len(R)
    M = [[int(i == j)+sign*x for j, x in enumerate(row)] for i, row in enumerate(R)]
    # Fixed-point Gauss-Jordan only proposes a dyadic inverse U. The interval
    # residual of the original matrix below is the invertibility certificate.
    aug = [[x.mid().lo for x in row]+[S*int(i == j) for j in range(n)] for i, row in enumerate(M)]
    for j in range(n):
        p = max(range(j, n), key=lambda r: abs(aug[r][j]))
        aug[j], aug[p] = aug[p], aug[j]
        pivot = aug[j][j]
        aug[j] = [x*S//pivot for x in aug[j]]
        for i, row in enumerate(aug):
            if i != j:
                k = row[j]
                aug[i] = [a-((b*k) >> P) for a, b in zip(row, aug[j])]
    U = [[point(x) for x in row[n:]] for row in aug]
    residual = [[int(i == j)-dot(row, col) for j, col in enumerate(zip(*U))] for i, row in enumerate(M)]
    r = matrix_norm(residual)
    assert r.hi < S
    norm_u = matrix_norm(U)
    # U=M^-1(I-E) gives the opposite inequality and a two-sided norm enclosure.
    norm = DIv((norm_u/(1+r)).lo, (norm_u/(1-r)).hi)
    x0 = [dot(row, rhs).mid() for row in U]
    err = norm*sum(abs(y-dot(row, x0)) for y, row in zip(rhs, M))
    return [x.widen(err.hi) for x in x0], norm, r, err


def finite_and_tail(short, Q, D, R, R0, norms):
    def targets(n, k):
        v, w = short.jets(q(n), k, 1)
        a, d = Q[n%36], D[n%36]
        return [v[0]/a, (v[1]-d*v[0])/a], [-w[0]/a, (d*w[0]-w[1])/a]

    y1, y2 = [], []
    for n in FIN:
        a, b = targets(n, H)
        y1 += a
        y2 += b
    plus = [2*C0*row[0]+a+b for row, a, b in zip(R0, y1, y2)]
    minus = [2*CABS*row[2]+a-b for row, a, b in zip(R0, y1, y2)]
    p, np, rp, ep = solve_mode(R, -1, plus)
    m, nm, rm, em = solve_mode(R, 1, minus)
    a1 = [(a+b)/2 for a, b in zip(p, m)]
    a2 = [(a-b)/2 for a, b in zip(p, m)]
    n1, n2 = [C0+sum(abs(x) for x in a) for a in (a1, a2)]

    first = sum(sum(abs(x) for arr in targets(n, h) for x in arr) for n in TAIL)
    ratio = exp(36*(PI*h-C_SCALE))
    # Handle signs/cancellation in the first period exactly. Only positive
    # integrand majorants are propagated geometrically in later periods.
    later = sum(short.absolute_targets(n, Q[n%36], D[n%36]) for n in TAIL)*ratio/(1-ratio)
    yt = DIv(first.lo, (first+later).hi)
    beta = norms["norm_A"]+norms["norm_C"]
    b, d = norms["norm_B"], norms["norm_D"]
    rho_p, rho_m = [d+b*beta*N for N in (np, nm)]
    assert max(rho_p.hi, rho_m.hi) < S
    rhs = yt+beta*(n1+n2)
    t1 = rhs/(1-rho_p)
    t2 = (rhs+2*CABS*norms["norm_KTV"])/(1-rho_m)
    norms.update(N_plus=np, N_minus=nm, Y_T_sum=yt, sum_norm_a12=n1+n2,
                 rho_plus=rho_p, rho_minus=rho_m, a_tail_l1_bound=(t1+t2)/2,
                 delta_af_l1_bound=b*(np*t1+nm*t2)/2)
    return a1, a2, dict(residual_plus=rp, residual_minus=rm, solve_radius_plus=ep,
                        solve_radius_minus=em, norm_a1=n1, norm_a2=n2,
                        Y_first_period=first, Y_later_upper=later)


def barriers(short, Q, env, norms, solves):
    per, local = list(Q.values()), [Q[n] for n in (16, 19, 21)]
    for a, b in zip(RES, RES[1:]+(36,)):
        # On a half-gap P(s)/(s-m)^2 is log-concave: log|sin| and
        # log|sin(x)/x| have nonpositive second derivatives. Its minimum
        # is at the shell (Q_m) or midpoint. The same bounds repeat every 36.
        mid = q(a+b, 2)
        p = ONE
        for r in RES:
            p *= (2*sincos(KAPPA*(mid-r))[0])**2
        val = p/q(b-a, 2)**2
        per.append(val)
        if 29 <= a+b <= 46:
            local.append(val)

    nmax = vmax([solves["norm_a1"], solves["norm_a2"]])+norms["delta_af_l1_bound"]
    result = {}
    for key, vals, lean_floor in (("14.5", local, q("3.13")), ("23", per, q(".054"))):
        s = q(key)
        v, w = short.jets(s, h, 2)
        # W has negative signed density throughout t>=1. The density of V,
        # t^2*(C_pos*t^3-C_neg), changes sign once from - to +. If its
        # integral at s0 is negative then it stays negative for s>=s0:
        # the extra exponential decreases in t, downweighting the positive
        # part relative to the negative part. Apply this both to the second
        # and (sign-reversed) third jets, with factors (c*t-pi*h)^2 and ^3.
        vs, _ = short.moments(s, 3)
        ph = PI*h
        third = sum(math.comb(3, j)*ph**(3-j)*(-C_SCALE)**j*
                    (short.cp*vs[5+j]-short.cn*vs[2+j]) for j in range(4))
        assert short.cp.hi < short.cn.lo and ph.hi < C_SCALE.lo and v[2].hi < 0 < third.lo
        vw = vmax([abs(v[2]), abs(w[2])])/2
        e = env[key]
        k = e["L"]*nmax+e["Vhat"]*CABS+e["T"]*norms["a_tail_l1_bound"]+vw
        min_product = vmin(vals)
        floor = min_product*CABS
        assert min_product.lo >= lean_floor.hi and floor.lo > k.hi
        result[key] = dict(barrier=floor, K_rem=k, ratio=floor/k, sine_floor=min_product, VW=vw)
    return result, nmax


class AtomicTaylor:
    """Local Taylor polynomials of the two real atomic sums and their jets."""

    degree = 18

    def __init__(self, V, columns, a1, a2):
        self.cache = {}
        self.modes = []
        high = []
        for a in (a1, a2):
            coeff = [C0]+list(a)
            cols = [columns[0][0]]+[col for n in FIN for col in columns[n]]
            high.append([dot(coeff, terms) for terms in zip(*cols)])
        low = [[v*amp for v in V] for amp in (-CABS, CABS)]
        for k, (one, two) in ((H, high), (h, low)):
            for a, b, (za, zb, lam) in zip(one, two, waves(k, h)):
                self.modes.extend([(za, (a, b)), (zb, (lam*b, lam*a))])

    def model(self, center):
        if center in self.cache:
            return self.cache[center]
        N = self.degree
        coeffs = [[ZERO]*(N+1) for _ in range(2)]
        remainder = [ZERO, ZERO]
        for z, amplitudes in self.modes:
            phase = cexp(z, point(center))
            # Bound |exp(z*s)| on the full quarter-unit neighbourhood.
            mz = abs(z)
            rem = exp(z.re*point(center)+abs(z.re)/4)*mz**(N+1)/math.factorial(N+1)
            for side, amp in enumerate(amplitudes):
                w = amp*phase
                for i in range(N+1):
                    coeffs[side][i] += w.re
                    w = (w*z)*q(1, i+1)
                remainder[side] += abs(amp)*rem
        rows = []
        for side, poly in enumerate(coeffs):
            jets = []
            for j in range(3):
                jets.append(([poly[i]*math.perm(i, j) for i in range(j, N+1)],
                             remainder[side]*math.perm(N+1, j)))
            rows.append(jets)
        self.cache[center] = rows
        return rows

    def at(self, s, order):
        center = ((s.mid().lo+S//8)//(S//4))*(S//4)
        delta = s-point(center)
        assert abs(delta).hi <= S//4
        result = []
        for jets in self.model(center):
            coeff, rem = jets[order]
            v = coeff[-1]
            for c in reversed(coeff[:-1]):
                v = c+v*delta
            result.append(v.widen((rem*abs(delta)**(self.degree+1-order)).hi))
        return result


def origin_proof(short, atomic, m0):
    deriv, j1 = [], []
    for k in range(40):
        s = hull(q(k, 1000), q(k+1, 1000))
        _, w = short.jets(s, h, 1)
        deriv.append((w[1]+atomic.at(s, 1)[1]).lo)
        j1.append(atomic.at(s, 0)[0].hi)
    # int t^6 exp(-xt) / int t^3 exp(-xt) >= (6!/3!) x^-3,
    # by the positive incomplete-gamma polynomials. Thus V' < 0 on this
    # whole interval and V(s) >= V(.04) > 0, exp(pi*h*s) >= 1.
    end = q(1, 25)
    assert (120*short.cp-short.cn*(C_SCALE*end)**3).lo > 0
    v, _ = short.jets(end, ZERO, 0)
    jr = point(v[0].lo-max(j1))
    slope = point(min(deriv))
    assert slope.lo > 2*m0.hi and jr.lo > m0.hi
    return dict(min_JH_prime=slope, bound_2M0=2*m0, ratio=slope/(2*m0), JR_lo=jr, boxes=40)


def mvt_lower(short, atomic, s, m, err):
    mid = s.mid()
    delta = s-mid
    v, w = short.jets(mid, h, 0)
    vb, wb = short.jets(s, h, 1)
    a, b = atomic.at(mid, 0)
    ap, bp = atomic.at(s, 1)
    jr = v[0]-a+(vb[1]-ap)*delta
    jh = w[0]+b+(wb[1]+bp)*delta
    # Natural bounds can improve the MVT enclosure on the steep repulsive core.
    ar, ah = atomic.at(s, 0)
    jr = vmax([jr, vb[0]-ar])
    jh = vmax([jh, wb[0]+ah])
    den = (s-m)**2
    assert den.lo > 0
    # Both actual values lie above these lower endpoints. Using the
    # larger divisor below also certifies the origin normalization in 19.
    den_h = den
    if m == 1 and s.lo <= S//2:
        den_h = vmax([den, s*(2-s)+q(1, 10**18)/err])
    return (jr/den).lo, (jh/den_h).lo


def half_cell(short, atomic, m, left, right, err, targets=None):
    # Rational partition endpoints eliminate seams at non-dyadic boundaries.
    # Intervals within 1/25 of the node bound the double-zero Taylor integral
    # by inf J''/2 along the entire path to m. Elsewhere use the MVT on J.
    l, r = F(left), F(right)
    near = F(m) + (F(1, 25) if l == m else F(-1, 25))
    if l == m:
        parts = [(l, near, True), (near, r, False)]
    else:
        assert r == m
        parts = [(l, near, False), (near, r, True)]
    thresholds = (err.hi, err.hi) if targets is None else targets
    minima = [None, None]
    counts = [0, 0]
    worst_depth = 0
    for a, b, is_near in parts:
        num = math.ceil((b-a)*16)
        stack = [(a+(b-a)*i/num, a+(b-a)*(i+1)/num, 0) for i in range(num)]
        while stack:
            x, y, depth = stack.pop()
            s = hull(q(x), q(y))
            if is_near:
                v, w = short.jets(s, h, 2)
                ar, ah = atomic.at(s, 2)
                bounds = ((v[2]-ar).lo//2, (w[2]+ah).lo//2)
            else:
                bounds = mvt_lower(short, atomic, s, m, err)
            if any(z <= lim for z, lim in zip(bounds, thresholds)):
                if depth >= 25:
                    raise ArithmeticError(f"failed cover m={m}, [{x},{y}], near={is_near}, "
                                          f"bounds={[z/S for z in bounds]}, required={[z/S for z in thresholds]}")
                mid = (x+y)/2
                stack.extend([(x, mid, depth+1), (mid, y, depth+1)])
                continue
            counts[is_near] += 1
            worst_depth = max(worst_depth, depth)
            minima = [z if old is None else min(z, old) for z, old in zip(bounds, minima)]
    ur, uh = map(point, minima)
    return dict(m=m, seg=f"[{float(l):.2f},{float(r):.2f}]", boxes=sum(counts),
                near_boxes=counts[1], far_boxes=counts[0], max_depth=worst_depth,
                iv_min_UR=ur, iv_min_UH=uh, tail_err=err, ratio=vmin([ur, uh])/err)


CELLS = [
    (1, ".04", "1", "0"), (1, "1", "2", "1"), (3, "2", "3", "2"),
    (3, "3", "3.5", "2"), (4, "3.5", "4", "2"), (4, "4", "5.5", "2"),
    (7, "5.5", "7", "2"), (7, "7", "8", "2"), (9, "8", "9", "2"),
    (9, "9", "10.5", "2"), (12, "10.5", "12", "2"), (12, "12", "12.5", "12"),
    (13, "12.5", "13", "12"), (13, "13", "14.5", "12")]


def decimal_bin(s, digits):
    # mp.nstr strips trailing zeros, so use its declared significant digits.
    v = F(s)
    a = abs(v)
    e = len(str(a.numerator))-len(str(a.denominator))
    if a < F(10)**e:
        e -= 1
    step = F(10)**(e-digits+1)
    return v-step/2, v+step/2


def reference_checks(result, short, atomic):
    path = os.path.join(RESULTS, "19_phase1a_rigorous_iv_certificate.json")
    with open(path, encoding="utf-8") as stream:
        old = json.load(stream)
    groups, directions = {}, {}
    decimals = old["exact_directed_decimal_bounds"]
    decimal_keys = {"operator_norms", "tail_145_23", "tail_23_inf", "origin_004",
                    "global_min_safety_ratio", "half_cells"}
    assert set(decimals) == decimal_keys
    for key in decimal_keys - {"half_cells", "global_min_safety_ratio"}:
        assert decimals[key].keys() == old[key].keys()

    def exact_decimal(s):
        if not isinstance(s, str) or not re.fullmatch(r"-?\d+(?:\.\d+)?(?:E[+-]?\d+)?", s):
            raise ValueError(f"invalid directed decimal string {s!r}")
        if len(Decimal(s).as_tuple().digits) > 35:
            raise ValueError(f"directed decimal has more than 35 significant digits: {s}")
        return F(s)

    def check(group, name, x, bounds):
        lo, hi = bounds
        if F(x.hi, S) < lo or F(x.lo, S) > hi:
            raise ArithmeticError(f"reference mismatch: {group}.{name}")
        groups.setdefault(group, []).append(name)

    def directed(group, name, x, v, s, upper, same_formula=True):
        exact = F.from_float(v)
        decimal = exact_decimal(s)
        witness = F(x.hi if upper else x.lo, S)
        for encoding, value in (("binary64", exact), ("decimal", decimal)):
            if (upper and value < witness) or (not upper and value > witness):
                raise ArithmeticError(f"wrong {encoding} direction: {group}.{name} = {value}, dyadic endpoint {witness}")
        directions[f"{group}.{name}"] = dict(binary64=str(exact), decimal=s, direction="up" if upper else "down",
                                             dyadic_endpoint=str(witness), passed=True)
        if same_formula:
            # Tightness as well as direction: the independent interval must meet
            # the single ulp on the INSIDE of the outward-rounded binary64.
            adjacent = F.from_float(math.nextafter(v, -math.inf if upper else math.inf))
            check(group, name, x, (adjacent, exact) if upper else (exact, adjacent))

    prior_source = old["lean_source_transcription"]
    current_source = result["lean_source_transcription"]
    assert {k: v for k, v in prior_source.items() if k != "checks"} == {
        k: v for k, v in current_source.items() if k != "checks"}
    assert prior_source["checks"].keys() == current_source["checks"].keys()
    for name, reference in prior_source["checks"].items():
        local = current_source["checks"][name]
        assert reference["passed"] and local["passed"]
        assert (reference["relation"], reference["rational"]) == (local["relation"], local["rational"])
    assert old["constants"].keys() == result["constants"].keys()
    for name, x in result["constants"].items():
        lo, hi = map(F, old["constants"][name])
        check("constants", name, x, (lo, hi))
    for name in ("finite_coeffs_a1", "finite_coeffs_a2"):
        for i, (x, s) in enumerate(zip(result[name], old[name], strict=True)):
            check(name, i, x, decimal_bin(s, 30))

    assert old["operator_norms"].keys() == result["operator_norms"].keys()
    for name, v in old["operator_norms"].items():
        directed("operator_norms", name, result["operator_norms"][name], v, decimals["operator_norms"][name], True)
    for group in ("tail_145_23", "tail_23_inf"):
        assert set(old[group]) == {"K_rem", "barrier", "ratio"}
        for name, v in old[group].items():
            directed(group, name, result[group][name], v, decimals[group][name], name == "K_rem")
    assert set(old["origin_004"]) == {"bound_2M0", "min_JH_prime", "ratio", "JR_lo"}
    for name, v in old["origin_004"].items():
        upper = name == "bound_2M0"
        x = result["origin_004"][name]
        directed("origin_004", name, x, v, decimals["origin_004"][name], upper, same_formula=upper)
    assert result["fixed_rationals"] == old["fixed_rationals"]
    directed("global", "global_min_safety_ratio", result["global_min_safety_ratio"],
             old["global_min_safety_ratio"], decimals["global_min_safety_ratio"], False)

    # Partition-specific lower bounds are independently reproved on the same
    # closed domain. Refine only where the initial dyadic witness is too weak.
    replay = []
    for cell, row, ref, dec in zip(CELLS, result["half_cells"], old["half_cells"], decimals["half_cells"], strict=True):
        m, l, r, key = cell
        assert (row["seg"], m) == (ref["seg"], ref["m"])
        assert set(ref) == {"m", "seg", "boxes", "iv_min_UR", "iv_min_UH", "tail_err", "ratio"}
        assert dec.keys() == ref.keys() and all(dec[k] == ref[k] for k in ("m", "seg", "boxes"))
        seg = row["seg"]
        directed("cell_errors", seg, row["tail_err"], ref["tail_err"], dec["tail_err"], True)
        def published_lower(k):
            return q(max(F.from_float(ref[k]), exact_decimal(dec[k])))
        ratio_limit = published_lower("ratio")*row["tail_err"]
        limits = tuple(max(published_lower(k).hi, ratio_limit.hi) for k in ("iv_min_UR", "iv_min_UH"))
        witness = row
        if any(row[k].lo <= lim for k, lim in zip(("iv_min_UR", "iv_min_UH"), limits)):
            witness = half_cell(short, atomic, m, l, r, row["tail_err"], limits)
        for name in ("iv_min_UR", "iv_min_UH", "ratio"):
            directed("half_cells."+seg, name, witness[name], ref[name], dec[name], False, same_formula=False)
        replay.append({k: witness[k] for k in ("seg", "boxes", "iv_min_UR", "iv_min_UH", "ratio")})
    for name, v in old.items():
        if isinstance(v, float) and name not in {"global_min_safety_ratio", "elapsed_sec"}:
            raise ValueError(f"unclassified floating certificate field {name}")
    count = sum(map(len, groups.values()))
    assert count >= 83 and len(directions) == 14+6+4+1+4*len(CELLS)
    return dict(file=os.path.basename(path), rounding_bin_overlaps=groups, rounding_bin_overlap_count=count,
                constants_compared_as_literal_decimals=len(old["constants"]),
                literal_decimal_constant_intersections=list(result["constants"]),
                reference_encoding="Constants use outward decimal intervals, coefficients use 30 significant "
                                   "digits to nearest, and binary64 / 35-digit decimal upper and lower bounds "
                                   "cover the corresponding outer dyadic endpoints.",
                directed_checks=directions, directed_check_count=len(directions), wrong_direction_count=0,
                strong_endpoint_directed_checks=True, strong_endpoint_checks=len(directions),
                directed_decimal_checks=len(directions),
                fixed_rationals_agree=True, lean_source_reports_agree=True, origin_lower_bounds_reproved=True,
                published_half_cell_lower_bounds_reproved=replay)


RAT = r"\d+(?:\s*/\s*\d+(?:\s*\^\s*\d+)?)?"


def rational(token):
    raw = re.sub(r"\s+", "", token)
    if not re.fullmatch("-?" + RAT, raw):
        raise ValueError(f"unsupported Lean rational {token!r}")
    num, slash, denominator = raw.partition("/")
    base, power, exponent = denominator.partition("^")
    return F(int(num), int(base)**(int(exponent) if power else 1) if slash else 1)


def uncomment_lean(src):
    # These modules have no string or character literals. Preserve line
    # boundaries, and interpret delimiters according to the active comment.
    parts = []
    pos = depth = 0
    code_token = re.compile(r'--[^\n]*|/-|"')
    block_token = re.compile(r"/-|-/")
    while pos < len(src):
        token = (block_token if depth else code_token).search(src, pos)
        end = token.start() if token else len(src)
        if depth:
            parts.append("\n" * src.count("\n", pos, end))
        else:
            parts.append(src[pos:end])
        if not token:
            break
        if token[0] == '"':
            raise ValueError("quoted Lean source is outside the certificate grammar")
        if token[0] == "/-":
            depth += 1
        elif token[0] == "-/":
            depth -= 1
        parts.append(" ")
        pos = token.end()
    if depth:
        raise ValueError("unterminated Lean block comment")
    return "".join(parts)


def declarations(path, *, audit_commands=False):
    src = uncomment_lean(path.read_text(encoding="utf-8"))
    matches = list(re.finditer(r"^(?:private )?(def|theorem|structure) ([\w.]+)\b", src, re.M))
    if audit_commands:
        # Section variables can enter theorem signatures. Reject other unparsed
        # top-level commands (e.g. a new variable, include, axiom or notation).
        commands = list(re.finditer(r"^\S", src, re.M))
        decl_starts = {m.start() for m in matches}
        directives = [" ".join(src[m.start():commands[i+1].start() if i+1 < len(commands) else len(src)].split())
                      for i, m in enumerate(commands) if m.start() not in decl_starts]
        variables = ("variable {F T : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] "
                     "[NormedAddCommGroup T] [NormedSpace ℝ T]")
        expected = ["import Mathlib.Analysis.Calculus.Taylor",
                    "import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral",
                    "import Mathlib.MeasureTheory.Integral.Gamma",
                    "import Conjectures.LJCrystallization.Lean.LJBochnerKernel",
                    "set_option autoImplicit false", "set_option relaxedAutoImplicit false",
                    "open Set MeasureTheory Filter LJBochnerKernel", "open scoped Topology",
                    "noncomputable section", "namespace LJMod36AtomicCert", "section Banach",
                    variables + " [CompleteSpace T]", "end Banach", "section Schur", variables,
                    "end Schur", "end LJMod36AtomicCert"]
        if directives != expected:
            raise ValueError(f"unexpected Lean module directives or section hypotheses: {directives}")
    out = {}
    for i, m in enumerate(matches):
        body = src[m.end():matches[i+1].start() if i+1 < len(matches) else len(src)]
        body = re.split(r"^(?:end|section|namespace|variable)\b", body, flags=re.M)[0]
        if m[2] in out:
            raise ValueError(f"duplicate Lean declaration {m[2]}")
        if m[1] == "theorem":
            body = re.split(r":=\s*(?:by\b|⟨)", body, maxsplit=1)[0]
        if m[1] == "structure":
            fields = re.split(r"\n  (?=[\w']+ : )", body)
            out[m[2]] = "\n".join(" ".join(field.split()) for field in fields)
        else:
            out[m[2]] = " ".join(body.split())
    return out


PAIRS = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}


def group_end(expr, start):
    """Exclusive end of a balanced Lean group, including nested binder types."""
    stack = [PAIRS[expr[start]]]
    for i in range(start + 1, len(expr)):
        char = expr[i]
        if char in PAIRS:
            stack.append(PAIRS[char])
        elif char in PAIRS.values():
            if stack.pop() != char:
                break
            if not stack:
                return i + 1
    raise ValueError(f"unbalanced Lean group: {expr[start:]}")


def split_outer(expr, delimiter):
    """Split on a delimiter only outside (), {}, [], and tuple brackets."""
    parts = []
    i = start = 0
    while i < len(expr):
        if expr[i] in PAIRS:
            i = group_end(expr, i)
        elif expr.startswith(delimiter, i):
            parts.append(expr[start:i])
            i += len(delimiter)
            start = i
        else:
            i += 1
    return [*parts, expr[start:]]


def declaration_records(name, body):
    """Each record is (binder or clause, left expression, operator, right expression)."""
    rows = []

    def add(site, lhs, op, rhs):
        def canonical(term):
            return str(rational(term)) if re.fullmatch(RAT, term) else term
        rows.append((site, canonical(lhs), op, canonical(rhs)))

    def proposition(site, expr):
        if expr.startswith("(") and group_end(expr, 0) == len(expr):
            proposition(site, expr[1:-1])
            return
        if expr.startswith(("∀ ", "∃ ")):
            head, comma, rest = expr.partition(", ")
            if not comma:
                raise ValueError(f"missing quantified body in {name}: {expr}")
            proposition(site + "." + head[0], head[2:])
            proposition(site + ".body", rest)
            return
        if expr.startswith("let "):
            # The general Schur conclusion defines ep and em before its existential.
            head, rest = re.split(r" (?=let |∃ )", expr[4:], maxsplit=1)
            lhs, rhs = head.split(" := ")
            add(site + ".let", lhs, "=", rhs)
            proposition(site + ".body", rest)
            return
        for connector in (" → ", " ∧ "):
            parts = split_outer(expr, connector)
            if len(parts) > 1:
                for i, part in enumerate(parts, 1):
                    proposition(f"{site}.{connector.strip()}{i}", part)
                return
        for relation in ("≤", "≥", "<", ">", "=", "≠", "∈", "⊆"):
            parts = split_outer(expr, " " + relation + " ")
            if len(parts) == 2:
                add(site, parts[0], relation, parts[1])
                return
        # Atomic predicates and types such as HasDerivAt have no infix relation.
        add(site, "", ":", expr)

    structure = body.split("\n")
    rest = structure[0]
    while rest and rest[0] in "([{":
        end = group_end(rest, 0)
        delim, contents = rest[0], rest[1:end - 1]
        rest = rest[end:].lstrip()
        if delim == "[":
            add("instance", "", ":", contents)
        else:
            binder, typ = contents.split(" : ", 1)
            proposition("{" + binder + "}" if delim == "{" else binder, typ)
    if len(structure) > 1:
        add("structure", name, ":", rest)
        for field in structure[1:]:
            field_name, typ = field.split(" : ", 1)
            proposition(field_name, typ)
    elif rest.startswith(":=") or re.match(r"^: (?:ℝ|Prop|BlockValues F T) :=", rest):
        typ, expr = rest.split(":=", 1)
        if typ.strip():
            add("type", name, ":", typ.removeprefix(": ").strip())
        expr = expr.strip()
        branch = 0
        while expr.startswith("if "):
            guard, branches = expr[3:].split(" then ", 1)
            value, expr = branches.split(" else ", 1)
            branch += 1
            proposition(f"if{branch}", guard)
            add(f"then{branch}", name, "=", value)
        if typ.strip() == ": Prop":
            proposition("definition", expr)
        else:
            add("else" if branch else "definition", name, "=", expr)
    elif rest.startswith(": "):
        proposition("result", rest[2:])
    else:
        raise ValueError(f"unhandled Lean declaration {name}: {rest}")
    return rows


# Ordered expected records, independent of the Lean file being checked.
# A blank left operand denotes an atomic type or predicate.
ATOMIC_MANIFEST = """
laplaceWeight
ℓ α |  | : | ℝ
type | laplaceWeight | : | ℝ
definition | laplaceWeight | = | (Real.pi ^ 6 / (120 * ℓ ^ 12)) * α ^ 5 - (Real.pi ^ 3 / ℓ ^ 6) * α ^ 2
Vlong
ℓ r |  | : | ℝ
type | Vlong | : | ℝ
definition | Vlong | = | ∫ α in Ioc (0 : ℝ) 1, laplaceWeight ℓ α * Real.exp (-Real.pi * α * r ^ 2)
Vshort
ℓ r |  | : | ℝ
type | Vshort | : | ℝ
definition | Vshort | = | ∫ α in Ioi (1 : ℝ), laplaceWeight ℓ α * Real.exp (-Real.pi * α * r ^ 2)
Wshort
ℓ k |  | : | ℝ
type | Wshort | : | ℝ
definition | Wshort | = | ∫ β in Ioi (1 : ℝ), (laplaceWeight ℓ β⁻¹ / β) * Real.exp (-Real.pi * β * k ^ 2)
moment
n |  | : | ℕ
c x |  | : | ℝ
definition | moment | = | x ^ n * Real.exp (-c * x)
moment_integrable
n |  | : | ℕ
{c} |  | : | ℝ
hc | 0 | < | c
result |  | : | IntegrableOn (moment n c) (Ioi 0)
moment_integral
n |  | : | ℕ
{c} |  | : | ℝ
hc | 0 | < | c
result | ∫ x in Ioi (0 : ℝ), moment n c x | = | (n.factorial : ℝ) / c ^ (n + 1)
weighted_moments
ℓ r |  | : | ℝ
result | (fun α => laplaceWeight ℓ α * Real.exp (-Real.pi * α * r ^ 2)) | = | (fun α => Real.pi ^ 6 / (120 * ℓ ^ 12) * moment 5 (Real.pi * r ^ 2) α - Real.pi ^ 3 / ℓ ^ 6 * moment 2 (Real.pi * r ^ 2) α)
lj_laplace_integral_exact
{ℓ r} |  | : | ℝ
hℓ | 0 | < | ℓ
hr | 0 | < | r
result | ∫ α in Ioi (0 : ℝ), laplaceWeight ℓ α * Real.exp (-Real.pi * α * r ^ 2) | = | ljPotential (ℓ * r)
lj_laplace_split
{ℓ r} |  | : | ℝ
hℓ | 0 | < | ℓ
hr | 0 | < | r
result | Vlong ℓ r + Vshort ℓ r | = | ljPotential (ℓ * r)
envelopeKernel
b h |  | : | ℝ
w.→1 |  | : | ℝ
w.→2 |  | : | ℝ
s α |  | : | ℝ
type | envelopeKernel | : | ℝ
definition | envelopeKernel | = | w α * (Real.pi * (α / b - h)) ^ 2 * Real.exp (-Real.pi * (α / b - h) * s)
vshort_and_wshort_second_deriv_envelope_antitone
w.→1 |  | : | ℝ
w.→2 |  | : | ℝ
hw.∀ | α | ∈ | Ioi (1 : ℝ)
hw.body | 0 | ≤ | w α
hi.∀ | s | ∈ | Ioi (0 : ℝ)
hi.body |  | : | IntegrableOn (envelopeKernel (√3 / 2) (17/50) w s) (Ioi 1)
result |  | : | AntitoneOn (fun s => ∫ α in Ioi (1 : ℝ), envelopeKernel (√3 / 2) (17/50) w s α) (Ioi 0)
neumann_series_invertible
K |  | : | T →L[ℝ] T
hK | ‖K‖ | < | 1
y |  | : | T
result.∃ |  | : | x : T
result.body.∧1 | x - K x | = | y
result.body.∧2.∀ |  | : | z
result.body.∧2.body.→1 | z - K z | = | y
result.body.∧2.body.→2 | z | = | x
result.body.∧3 | ‖x‖ | ≤ | ‖y‖ / (1 - ‖K‖)
CurvatureBound
f.→1 |  | : | ℝ
f.→2 |  | : | ℝ
S |  | : | Set ℝ
M |  | : | ℝ
structure | CurvatureBound | : | : Prop where
smooth.∀ | t | ∈ | S
smooth.body |  | : | ContDiffAt ℝ 2 f t
bound.∀ | t | ∈ | S
bound.body | |deriv (deriv f) t| | ≤ | 2 * M
CurvatureBound.restrict
{f}.→1 |  | : | ℝ
{f}.→2 |  | : | ℝ
{S U} |  | : | Set ℝ
{M} |  | : | ℝ
h |  | : | CurvatureBound f S M
hU | U | ⊆ | S
result |  | : | CurvatureBound f U M
deleted_jet_abs_le
{φ}.→1 |  | : | ℝ
{φ}.→2 |  | : | ℝ
{m v M} |  | : | ℝ
hf |  | : | CurvatureBound φ (uIcc m (m + v)) M
h0 | φ m | = | 0
h1 | deriv φ m | = | 0
result | |φ (m + v)| | ≤ | M * v ^ 2
deleted_jet_sign_transfer
{J Jtilde ΔJ}.→1 |  | : | ℝ
{J Jtilde ΔJ}.→2 |  | : | ℝ
{m v c M} |  | : | ℝ
hJ | J (m + v) | = | Jtilde (m + v) + ΔJ (m + v)
hf |  | : | CurvatureBound ΔJ (uIcc m (m + v)) M
h0 | ΔJ m | = | 0
h1 | deriv ΔJ m | = | 0
ht | c * v ^ 2 | ≤ | Jtilde (m + v)
hc | M | ≤ | c
result | 0 | ≤ | J (m + v)
slope_from_one
{f}.→1 |  | : | ℝ
{f}.→2 |  | : | ℝ
{M t} |  | : | ℝ
hf |  | : | CurvatureBound f (Icc 0 1) M
h1 | deriv f 1 | = | 0
ht | t | ∈ | Icc 0 1
result | -(2 * M) * (1 - t) | ≤ | deriv f t
origin_slope_transfer_nonneg
{J Jtilde ΔJ}.→1 |  | : | ℝ
{J Jtilde ΔJ}.→2 |  | : | ℝ
{δ M0 c0} |  | : | ℝ
hδ | 0 | < | δ
hδ1 | δ | ≤ | 1
hJ.∀ | t | ∈ | Icc 0 δ
hJ.body | J t | = | Jtilde t + ΔJ t
h0 | J 0 | = | 0
h1 | deriv ΔJ 1 | = | 0
hf |  | : | CurvatureBound ΔJ (Icc 0 1) M0
ht.∀ | t | ∈ | Icc 0 δ
ht.body |  | : | HasDerivAt Jtilde (deriv Jtilde t) t
hslope.∀ | t | ∈ | Icc 0 δ
hslope.body | c0 | ≤ | deriv Jtilde t
hc | 2 * M0 | ≤ | c0
result.∀ | s | ∈ | Icc 0 δ
result.body | 0 | ≤ | J s
origin_interval_error_bounds
{ΔJ}.→1 |  | : | ℝ
{ΔJ}.→2 |  | : | ℝ
{M0} |  | : | ℝ
hf |  | : | CurvatureBound ΔJ (Icc 0 1) M0
hz | 0 | ≤ | ΔJ 0
h0 | ΔJ 1 | = | 0
h1 | deriv ΔJ 1 | = | 0
{s} |  | : | ℝ
hs | s | ∈ | Icc 0 1
result.∧1 | -M0 * s * (2 - s) | ≤ | ΔJ s
result.∧2 | -M0 * (1 - s) ^ 2 | ≤ | ΔJ s
sin_div_x_log_deriv_antitone
{x} |  | : | ℝ
hx | x | ∈ | Ioo 0 Real.pi
result | x⁻¹ ^ 2 - (Real.sin x)⁻¹ ^ 2 | ≤ | 0
sine_sq_factor_log_concave
{g}.→1 |  | : | ℝ
{g}.→2 |  | : | ℝ
{a b} |  | : | ℝ
hg.∀ | t | ∈ | Icc a b
hg.body | 0 | < | g t
hc |  | : | ConcaveOn ℝ (Icc a b) (Real.log ∘ g)
{s} |  | : | ℝ
hs | s | ∈ | Icc a b
result | min (g a) (g b) | ≤ | g s
unbounded_tail_nonneg_of_barrier
{J J0 P}.→1 |  | : | ℝ
{J J0 P}.→2 |  | : | ℝ
{C_abs bar K s m} |  | : | ℝ
hC | 0 | ≤ | C_abs
hJ | J s | = | C_abs * P s + J0 s
hf |  | : | CurvatureBound J0 (uIcc m s) K
h0 | J0 m | = | 0
h1 | deriv J0 m | = | 0
hp | bar * (s - m) ^ 2 | ≤ | P s
hbar | K | ≤ | C_abs * bar
result | 0 | ≤ | J s
poisson_equilibrium_zero_gap
f fhat.→1 |  | : | Point2
f fhat.→2 |  | : | ℝ
E_lat R_dual.→1 |  | : | ℝ
E_lat R_dual.→2 |  | : | ℝ
{e} |  | : | ℝ
hE |  | : | HasDerivAt E_lat 0 1
he | E_lat 1 | = | e
hP.∀ | l | > | 0
hP.body | f 0 + 2 * E_lat l | = | l⁻¹ ^ 2 * fhat 0 + R_dual l
hz | R_dual 1 | = | 0
hd |  | : | HasDerivAt R_dual 0 1
result.∧1 | fhat 0 | = | 0
result.∧2 | -(1 / 2 : ℝ) * f 0 | = | e
Mode
R |  | : | F →L[ℝ] F
B |  | : | T →L[ℝ] F
Q |  | : | F →L[ℝ] T
D |  | : | T →L[ℝ] T
y |  | : | T
p |  | : | F
w |  | : | T
type | Mode | : | Prop
definition.∧1 | p | = | R p + B w
definition.∧2 | w | = | Q p + D w + y
solve_mode
instance |  | : | CompleteSpace T
R L |  | : | F →L[ℝ] F
B |  | : | T →L[ℝ] F
Q |  | : | F →L[ℝ] T
D |  | : | T →L[ℝ] T
hr | (1 - R).comp L | = | 1
hl | L.comp (1 - R) | = | 1
{N b β δ d} |  | : | ℝ
hL | ‖L‖ | ≤ | N
hB | ‖B‖ | ≤ | b
hQ | ‖Q‖ | ≤ | β
hD | ‖D‖ | ≤ | δ
hρ | δ + b * β * N | < | 1
y |  | : | T
hy | ‖y‖ | ≤ | d
result.∃ |  | : | p w
result.body.∧1 |  | : | Mode R B Q D y p w
result.body.∧2.∀ |  | : | p' w'
result.body.∧2.body.→1 |  | : | Mode R B Q D y p' w'
result.body.∧2.body.→2.∧1 | p' | = | p
result.body.∧2.body.→2.∧2 | w' | = | w
result.body.∧3 | ‖w‖ | ≤ | d / (1 - (δ + b * β * N))
result.body.∧4 | ‖p‖ | ≤ | N * b * (d / (1 - (δ + b * β * N)))
BlockValues
F T |  | : | Type*
structure | BlockValues | : | where
u1 |  | : | F
u2 |  | : | F
w1 |  | : | T
w2 |  | : | T
CoupledSystem
R |  | : | F →L[ℝ] F
B |  | : | T →L[ℝ] F
C A |  | : | F →L[ℝ] T
D |  | : | T →L[ℝ] T
r1 r2 |  | : | F
s1 s2 |  | : | T
z |  | : | BlockValues F T
type | CoupledSystem | : | Prop
definition.∧1 | z.u1 | = | R z.u2 + B z.w2 + r1
definition.∧2 | z.u2 | = | R z.u1 + B z.w1 + r2
definition.∧3 | z.w1 | = | C z.u2 + D z.w2 - A z.u1 + s1
definition.∧4 | z.w2 | = | C z.u1 + D z.w1 - A z.u2 + s2
reconstruct
a1 a2 p m |  | : | F
v t |  | : | T
type | reconstruct | : | BlockValues F T
definition | reconstruct | = | ⟨a1 + (1/2 : ℝ) • (p + m), a2 + (1/2 : ℝ) • (p - m), (1/2 : ℝ) • (v + t), (1/2 : ℝ) • (v - t)⟩
half_norms
x y |  | : | F
{X Y} |  | : | ℝ
hx | ‖x‖ | ≤ | X
hy | ‖y‖ | ≤ | Y
result.∧1 | ‖(1/2 : ℝ) • (x + y)‖ | ≤ | 1/2 * (X + Y)
result.∧2 | ‖(1/2 : ℝ) • (x - y)‖ | ≤ | 1/2 * (X + Y)
schur_neumann_coupled_system
instance |  | : | CompleteSpace T
R |  | : | F →L[ℝ] F
B |  | : | T →L[ℝ] F
C A |  | : | F →L[ℝ] T
D |  | : | T →L[ℝ] T
Lplus Lminus |  | : | F →L[ℝ] F
hpr | (1 - R).comp Lplus | = | 1
hpl | Lplus.comp (1 - R) | = | 1
hmr | (1 + R).comp Lminus | = | 1
hml | Lminus.comp (1 + R) | = | 1
{Nplus Nminus bB beta delta dp dm} |  | : | ℝ
hLp | ‖Lplus‖ | ≤ | Nplus
hLm | ‖Lminus‖ | ≤ | Nminus
hB | ‖B‖ | ≤ | bB
hCA | ‖C‖ + ‖A‖ | ≤ | beta
hD | ‖D‖ | ≤ | delta
hρp | delta + bB * beta * Nplus | < | 1
hρm | delta + bB * beta * Nminus | < | 1
r1 r2 |  | : | F
s1 s2 |  | : | T
a1 a2 |  | : | F
ha1 | a1 | = | R a2 + r1
ha2 | a2 | = | R a1 + r2
hdp | ‖(C - A) (a1 + a2) + (s1 + s2)‖ | ≤ | dp
hdm | ‖(-C - A) (a1 - a2) + (s1 - s2)‖ | ≤ | dm
result.let | ep | = | dp / (1 - (delta + bB * beta * Nplus))
result.body.let | em | = | dm / (1 - (delta + bB * beta * Nminus))
result.body.body.∃ |  | : | z
result.body.body.body.∧1 |  | : | CoupledSystem R B C A D r1 r2 s1 s2 z
result.body.body.body.∧2.∀ |  | : | z'
result.body.body.body.∧2.body.→1 |  | : | CoupledSystem R B C A D r1 r2 s1 s2 z'
result.body.body.body.∧2.body.→2 | z' | = | z
result.body.body.body.∧3 | ‖z.w1‖ | ≤ | 1/2 * (ep + em)
result.body.body.body.∧4 | ‖z.w2‖ | ≤ | 1/2 * (ep + em)
result.body.body.body.∧5 | ‖z.u1 - a1‖ | ≤ | 1/2 * (Nplus * bB * ep + Nminus * bB * em)
result.body.body.body.∧6 | ‖z.u2 - a2‖ | ≤ | 1/2 * (Nplus * bB * ep + Nminus * bB * em)
Nplus
type | Nplus | : | ℝ
definition | Nplus | = | 404/25
Nminus
type | Nminus | : | ℝ
definition | Nminus | = | 389/100
bB
type | bB | : | ℝ
definition | bB | = | 335
beta
type | beta | : | ℝ
definition | beta | = | 1/4000000000
delta
type | delta | : | ℝ
definition | delta | = | 23/1000000000
KTV
type | KTV | : | ℝ
definition | KTV | = | 127/1000000000
C_abs
type | C_abs | : | ℝ
definition | C_abs | = | 29151/250000
sumNormA
type | sumNormA | : | ℝ
definition | sumNormA | = | 92
YT_sum
type | YT_sum | : | ℝ
definition | YT_sum | = | 1/10000000000000000000000000
rhoPlus
definition | rhoPlus | = | delta + bB * beta * Nplus
rhoMinus
definition | rhoMinus | = | delta + bB * beta * Nminus
plusTail
β |  | : | ℝ
definition | plusTail | = | (YT_sum + β * sumNormA) / (1 - rhoPlus)
minusTail
β |  | : | ℝ
definition | minusTail | = | (YT_sum + β * sumNormA + 2 * C_abs * KTV) / (1 - rhoMinus)
finiteError
β |  | : | ℝ
definition | finiteError | = | (Nplus * bB * plusTail β + Nminus * bB * minusTail β) / 2
betaResidual
type | betaResidual | : | ℝ
definition | betaResidual | = | 49/200000000000
a_tail_bound
definition | a_tail_bound | = | (plusTail beta + minusTail beta) / 2
delta_af_bound
definition | delta_af_bound | = | finiteError betaResidual
lj_mod36_contraction_certified
result.∧1 | rhoPlus | < | 7/5000000
result.∧2 | rhoMinus | < | 1/2500000
result.∧3 | rhoPlus | < | 1
result.∧4 | rhoMinus | < | 1
lj_mod36_tail_and_finite_error_certified
result.∧1 | a_tail_bound | < | 19/500000000
result.∧2 | delta_af_bound | < | 3/31250
result.∧3 | (7/10^15 : ℝ) + 244473/10^15 | ≤ | betaResidual
result.∧4 | betaResidual | ≤ | beta
result.∧5 | 3/31250 | < | finiteError beta
lj_mod36_schur_error_bounds
{F T} |  | : | Type*
instance |  | : | NormedAddCommGroup F
instance |  | : | NormedSpace ℝ F
instance |  | : | NormedAddCommGroup T
instance |  | : | NormedSpace ℝ T
instance |  | : | CompleteSpace T
R |  | : | F →L[ℝ] F
B |  | : | T →L[ℝ] F
C A |  | : | F →L[ℝ] T
D |  | : | T →L[ℝ] T
Lp Lm |  | : | F →L[ℝ] F
hpr | (1 - R).comp Lp | = | 1
hpl | Lp.comp (1 - R) | = | 1
hmr | (1 + R).comp Lm | = | 1
hml | Lm.comp (1 + R) | = | 1
hLp | ‖Lp‖ | ≤ | Nplus
hLm | ‖Lm‖ | ≤ | Nminus
hB | ‖B‖ | ≤ | bB
hD | ‖D‖ | ≤ | delta
hC | ‖C‖ | ≤ | 7/1000000000000000
hA | ‖A‖ | ≤ | 244473/1000000000000000
r1 r2 |  | : | F
s1 s2 |  | : | T
a1 a2 |  | : | F
ha1 | a1 | = | R a2 + r1
ha2 | a2 | = | R a1 + r2
ha | ‖a1‖ + ‖a2‖ | ≤ | sumNormA
hs | ‖s1 + s2‖ | ≤ | YT_sum
hd | ‖s1 - s2‖ | ≤ | YT_sum + 2 * C_abs * KTV
result.∃ |  | : | z
result.body.∧1 |  | : | CoupledSystem R B C A D r1 r2 s1 s2 z
result.body.∧2.∀ |  | : | z'
result.body.∧2.body.→1 |  | : | CoupledSystem R B C A D r1 r2 s1 s2 z'
result.body.∧2.body.→2 | z' | = | z
result.body.∧3 | ‖z.w1‖ | ≤ | a_tail_bound
result.body.∧4 | ‖z.w2‖ | ≤ | a_tail_bound
result.body.∧5 | ‖z.u1 - a1‖ | ≤ | delta_af_bound
result.body.∧6 | ‖z.u2 - a2‖ | ≤ | delta_af_bound
finiteColumn
s |  | : | ℝ
type | finiteColumn | : | ℝ
if1 | 23 | ≤ | s
then1 | finiteColumn | = | 11/500000
if2 | 29/2 | ≤ | s
then2 | finiteColumn | = | 23/5000
if3 | 12 | ≤ | s
then3 | finiteColumn | = | 11/500
if4 | 2 | ≤ | s
then4 | finiteColumn | = | 1373/100
if5 | 1 | ≤ | s
then5 | finiteColumn | = | 2251/50
else | finiteColumn | = | 1498
tailColumn
s |  | : | ℝ
type | tailColumn | : | ℝ
if1 | 12 | ≤ | s
then1 | tailColumn | = | 408
if2 | 2 | ≤ | s
then2 | tailColumn | = | 773
if3 | 1 | ≤ | s
then3 | tailColumn | = | 1137
else | tailColumn | = | 25971
tail_curv_err
s |  | : | ℝ
definition | tail_curv_err | = | finiteColumn s * delta_af_bound + tailColumn s * a_tail_bound
lj_mod36_curvature_envelopes_certified
result.∧1 | tail_curv_err 0 | < | 29/200
result.∧2 | tail_curv_err 1 | < | 11/2500
result.∧3 | tail_curv_err 2 | < | 7/5000
result.∧4 | tail_curv_err 12 | < | 9/500000
result.∧5 | tail_curv_err (29/2) | < | 1/62500
result.∧6 | tail_curv_err 23 | < | 1/62500
firstTailRemainder
type | firstTailRemainder | : | ℝ
definition | firstTailRemainder | = | 46/10000 * 51 + 13/10000 * C_abs + 408 * (38/10^9) + 1/10^14
lastTailRemainder
type | lastTailRemainder | : | ℝ
definition | lastTailRemainder | = | 22/10^6 * 51 + 4/10^6 * C_abs + 408 * (38/10^9) + 1/10^20
lj_mod36_unbounded_tail_barriers_certified
result.∧1 | firstTailRemainder | < | C_abs * (313/100)
result.∧2 | lastTailRemainder | < | C_abs * (54/1000)
result.∧3 | (3/2) * firstTailRemainder | < | C_abs * (313/100)
result.∧4 | (11/2) * lastTailRemainder | < | C_abs * (54/1000)
sineProduct
s |  | : | ℝ
type | sineProduct | : | ℝ
definition | sineProduct | = | ∏ a ∈ mod36Residues, (2 * Real.sin (Real.pi / 36 * (s - (a : ℝ)))) ^ 2
shellParameter
u |  | : | Point2
type | shellParameter | : | ℝ
definition | shellParameter | = | (√3 / 2) * ‖u‖ ^ 2
shellWeight
s |  | : | ℝ
type | shellWeight | : | ℝ
definition | shellWeight | = | Real.exp (Real.pi * (17/50) * s)
AtomicBarriers
J.→1 |  | : | ℝ
J.→2 |  | : | ℝ
start |  | : | ℝ
structure | AtomicBarriers | : | where
finitePart.→1 |  | : | ℝ
finitePart.→2 |  | : | ℝ
correction.→1 |  | : | ℝ
correction.→2 |  | : | ℝ
remainder.→1 |  | : | ℝ
remainder.→2 |  | : | ℝ
split.∀ | s | > | 0
split.body | J s | = | finitePart s + correction s
finiteCells.∀ | s | > | start
finiteCells.body.→1 | s | ≤ | 29/2
finiteCells.body.→2.∃ |  | : | m : ℕ
finiteCells.body.→2.body.∧1 | (m : ℤ) % 36 | ∈ | mod36Residues
finiteCells.body.→2.body.∧2 | correction m | = | 0
finiteCells.body.→2.body.∧3 | deriv correction m | = | 0
finiteCells.body.→2.body.∧4 |  | : | CurvatureBound correction (uIcc (m : ℝ) s) (tail_curv_err (min (m : ℝ) s))
finiteCells.body.→2.body.∧5 | tail_curv_err (min (m : ℝ) s) * (s - m) ^ 2 | ≤ | finitePart s
tailSplit.∀ | s | ≥ | 29/2
tailSplit.body | J s | = | C_abs * sineProduct s + remainder s
tailCells.∀ | s | ≥ | 29/2
tailCells.body.∃ |  | : | m : ℕ
tailCells.body.body.∧1 | (m : ℤ) % 36 | ∈ | mod36Residues
tailCells.body.body.∧2 | remainder m | = | 0
tailCells.body.body.∧3 | deriv remainder m | = | 0
tailCells.body.body.∧4 |  | : | CurvatureBound remainder (uIcc (m : ℝ) s) (if s < 23 then firstTailRemainder else lastTailRemainder)
tailCells.body.body.∧5 | (if s < 23 then 313/100 else 54/1000) * (s - m) ^ 2 | ≤ | sineProduct s
AtomicBarriers.nonneg
{J}.→1 |  | : | ℝ
{J}.→2 |  | : | ℝ
{start s} |  | : | ℝ
H |  | : | AtomicBarriers J start
hs | 0 | < | s
hstart | start | < | s
result | 0 | ≤ | J s
lj2d_zero_gap_crystallization_master
Z6 Z12 ℓ |  | : | ℝ
hℓ | 0 | < | ℓ
f fhat.→1 |  | : | Point2
f fhat.→2 |  | : | ℝ
hint |  | : | Integrable fhat
hinv.∀ |  | : | u
hinv.body | f u | = | ∫ ξ, fhat ξ * Real.cos (2 * Real.pi * inner ℝ u ξ)
E_lat R_dual JR JH.→1 |  | : | ℝ
E_lat R_dual JR JH.→2 |  | : | ℝ
hE |  | : | HasDerivAt E_lat 0 1
he | E_lat 1 | = | e_tri Z6 Z12
hPoisson.∀ | l | > | 0
hPoisson.body | f 0 + 2 * E_lat l | = | l⁻¹ ^ 2 * fhat 0 + R_dual l
hz | R_dual 1 | = | 0
hd |  | : | HasDerivAt R_dual 0 1
realSlack.∀ | u | ≠ | 0
realSlack.body | JR (shellParameter u) | = | shellWeight (shellParameter u) * (ljPotential (ℓ * ‖u‖) - f u)
dualSlack.∀ |  | : | u
dualSlack.body | JH (shellParameter u) | = | shellWeight (shellParameter u) * fhat u
Hreal |  | : | AtomicBarriers JR 0
Hdual |  | : | AtomicBarriers JH (1/25)
originSplit | JH 0 | = | Hdual.finitePart 0 + Hdual.correction 0
originCurv |  | : | CurvatureBound Hdual.correction (Icc 0 1) (tail_curv_err 0)
originJet | deriv Hdual.correction 1 | = | 0
originSlope.∀ | s | ∈ | Icc 0 (1/25 : ℝ)
originSlope.body.∧1 |  | : | HasDerivAt Hdual.finitePart (deriv Hdual.finitePart s) s
originSlope.body.∧2 | 44 | ≤ | deriv Hdual.finitePart s
ε.→1 |  | : | ℕ
ε.→2 |  | : | ℝ
hε |  | : | Tendsto ε atTop (𝓝 0)
hupper.∀ | N | ≥ | 1
hupper.body.∃.→1 |  | : | X : Fin N
hupper.body.∃.→2 |  | : | Point2
hupper.body.body.∧1 |  | : | CollisionFree X
hupper.body.body.∧2 | ljEnergy X / N | ≤ | e_tri Z6 Z12 + ε N
result.∧1.∀ | N | ≥ | 1
result.∧1.body.∀.→1 |  | : | X : Fin N
result.∧1.body.∀.→2 |  | : | Point2
result.∧1.body.body.→1 |  | : | CollisionFree X
result.∧1.body.body.→2 | e_tri Z6 Z12 | ≤ | ljEnergy X / N
result.∧2 |  | : | Tendsto E_min atTop (𝓝 (e_tri Z6 Z12))
"""


def audit_atomic_declarations(atomic):
    expected = {}
    for line in ATOMIC_MANIFEST.strip().splitlines():
        if " | " in line:
            rows.append(tuple(line.split(" | ")))
        else:
            rows = expected[line] = []
    if atomic.keys() != expected.keys():
        raise ValueError(f"Lean declaration manifest mismatch: {sorted(atomic.keys() ^ expected.keys())}")
    actual = {}
    for name, body in atomic.items():
        rows = actual[name] = declaration_records(name, body)
        if rows != expected[name]:
            for i in range(max(len(rows), len(expected[name]))):
                got, want = rows[i:i+1], expected[name][i:i+1]
                if got != want:
                    raise ValueError(f"Lean manifest {name}, clause {i+1}: got {got}, expected {want}")
    return actual


def lean_source(path):
    """Decode the numerical declarations; reject unhandled syntax in the certificate."""
    path = Path(path)
    atomic = declarations(path, audit_commands=True)
    explicit = declarations(path.with_name("LJ2DExplicitCertSoundness.lean"))
    return decode_lean_source(path, atomic, explicit)


def decode_lean_source(path, atomic, explicit):
    records = audit_atomic_declarations(atomic)
    selected = list(atomic)[list(atomic).index("Nplus"):]
    def match(pattern, text):
        found = re.fullmatch(pattern, text)
        if not found:
            raise ValueError(f"unhandled Lean certificate expression: {text}")
        return found.groups()

    def captures(pattern, text):
        return tuple(map(rational, match(pattern.replace("@", f"({RAT})"), text)))

    scalar_names = ("Nplus", "Nminus", "bB", "beta", "delta", "KTV", "C_abs", "sumNormA",
                    "YT_sum", "betaResidual")
    # Numeric consequences use the actual fields after the ordered manifest check.
    d = {name: F(records[name][-1][3]) for name in scalar_names}
    rp, rm = [d["delta"]+d["bB"]*d["beta"]*d[n] for n in ("Nplus", "Nminus")]
    def errors(beta):
        y = d["YT_sum"]+beta*d["sumNormA"]
        p, m = y/(1-rp), (y+2*d["C_abs"]*d["KTV"])/(1-rm)
        return (p+m)/2, d["bB"]*(d["Nplus"]*p+d["Nminus"]*m)/2
    tail, coarse = errors(d["beta"])
    _, finite = errors(d["betaResidual"])

    contraction = tuple(F(rhs) for _, _, _, rhs in records["lj_mod36_contraction_certified"])
    error = captures(r": a_tail_bound < @ ∧ delta_af_bound < @ ∧ \(@ : ℝ\) \+ @ ≤ betaResidual ∧ "
                     r"betaResidual ≤ beta ∧ @ < finiteError beta",
                     atomic["lj_mod36_tail_and_finite_error_certified"])
    schur = {site: rhs for site, _, _, rhs in records["lj_mod36_schur_error_bounds"]}
    assert (F(schur["hC"]), F(schur["hA"])) == error[2:4]

    def column(name):
        pieces = {}
        for site, lhs, _, rhs in records[name]:
            if site.startswith("if"):
                level = F(lhs)
            elif site.startswith("then"):
                pieces[level] = F(rhs)
            elif site == "else":
                pieces[F(0)] = F(rhs)
        return pieces
    columns = {name: column(name) for name in ("finiteColumn", "tailColumn")}
    levels = list(map(F, LEVELS))
    assert sorted(columns["finiteColumn"]) == levels
    assert sorted(columns["tailColumn"]) == levels[:4]
    def cap(name, level):
        pieces = columns[name]
        return pieces[max(k for k in pieces if k <= level)]
    curvature = {rational(lhs.removeprefix("tail_curv_err ").strip("()")): F(rhs)
                 for _, lhs, _, rhs in records["lj_mod36_curvature_envelopes_certified"]}
    assert sorted(curvature) == levels

    names = ("firstTailRemainder", "lastTailRemainder")
    components = {name: captures(r": ℝ := @ \* @ \+ @ \* C_abs \+ @ \* \(@\) \+ @",
                                  atomic[name]) for name in names}
    remainders = {}
    for name, (lcap, ncap, vcap, tcap, tailcap, vwcap) in components.items():
        remainders[name] = lcap*ncap+vcap*d["C_abs"]+tcap*tailcap+vwcap
    barrier = captures(r": firstTailRemainder < C_abs \* \(@\) ∧ lastTailRemainder < C_abs \* \(@\) ∧ "
                       r"\(@\) \* firstTailRemainder < C_abs \* \(@\) ∧ "
                       r"\(@\) \* lastTailRemainder < C_abs \* \(@\)",
                       atomic["lj_mod36_unbounded_tail_barriers_certified"])
    assert barrier[:2] == (barrier[3], barrier[5])

    cells = atomic["AtomicBarriers"]
    first = re.findall(r"(?:s ≤ |s ≥ )("+RAT+r")", cells)
    split = re.findall(r"if s < ("+RAT+r") then", cells)
    floors = re.search(r"then ("+RAT+r") else ("+RAT+r")\) \* \(s - m\) \^ 2 ≤ sineProduct", cells)
    assert floors and tuple(map(rational, floors.groups())) == barrier[:2]
    assert list(map(rational, first)) == [levels[-2]]*3
    assert list(map(rational, split)) == [levels[-1]]*2
    master = atomic["lj2d_zero_gap_crystallization_master"]
    origin = re.search(r"originSlope : ∀ s ∈ Icc 0 \(("+RAT+r") : ℝ\), .*? ∧ ("+RAT+r") ≤ deriv", master)
    assert origin
    origin_end, slope = map(rational, origin.groups())
    assert f"(Hreal : AtomicBarriers JR 0) (Hdual : AtomicBarriers JH ({origin[1]}))" in master
    assert origin_end == F(1, 25)
    weight, = captures(r"\(s : ℝ\) : ℝ := Real.exp \(Real.pi \* \(@\) \* s\)", atomic["shellWeight"])
    assert weight == F(17, 50)

    primary = dict(N_plus=d["Nplus"], N_minus=d["Nminus"], norm_B=d["bB"], norm_D=d["delta"],
                   norm_KTV=d["KTV"], sum_norm_a12=d["sumNormA"], Y_T_sum=d["YT_sum"],
                   betaResidual=d["betaResidual"], rho_plus=contraction[0], rho_minus=contraction[1],
                   a_tail_l1_bound=error[0], delta_af_l1_bound=error[1])
    upper = dict(norm_C=error[2], norm_A=error[3], beta=d["beta"])
    lower = dict(originSlope=slope)
    exact_checks = {}
    def exact_check(name, x, op, y):
        passed = {"<": x < y, "≤": x <= y, "=": x == y}[op]
        if not passed:
            raise ArithmeticError(f"{name}: {x} {op} {y} fails")
        exact_checks[name] = dict(left=str(x), relation=op, right=str(y), passed=True)

    lean_err = {}
    for key, level in zip(LEVELS, levels):
        lc, tc = cap("finiteColumn", level), cap("tailColumn", level)
        lean_err[key] = lc*finite+tc*tail
        upper.update({f"L_{key}": lc, f"T_{key}": tc, f"tail_curv_err_{key}": curvature[level],
                      f"lean_tail_curv_err_{key}": lean_err[key]})
        exact_check(f"tail_curv_err_{key}", lean_err[key], "<", curvature[level])
    for i, (key, name) in enumerate(zip(LEVELS[-2:], names)):
        lc, nc, vc, tc, ac, wc = components[name]
        finite_name = "finite_norm_with_correction" if i == 0 else f"finite_norm_{key}"
        upper.update({f"rem_L_{key}": lc, finite_name: nc, f"Vhat_{key}": vc,
                      f"rem_T_{key}": tc, f"rem_tail_{key}": ac, f"VW_{key}": wc,
                      f"K_rem_{key}": remainders[name]})
        factor = (barrier[2], barrier[4])[i]
        lower.update({f"sine_floor_{key}": barrier[i], f"tail_ratio_{key}": factor})
        floor = d["C_abs"]*barrier[i]
        exact_check(name, remainders[name], "<", floor)
        exact_check(name+"_scaled", factor*remainders[name], "<", floor)
    for name, value, cap in zip(("rhoPlus_cap", "rhoMinus_cap", "rhoPlus_unit", "rhoMinus_unit"),
                                (rp, rm, rp, rm), contraction, strict=True):
        exact_check(name, value, "<", cap)
    exact_check("a_tail_bound", tail, "<", error[0])
    exact_check("delta_af_bound", finite, "<", error[1])
    exact_check("hC_plus_hA", error[2]+error[3], "≤", d["betaResidual"])
    exact_check("betaResidual", d["betaResidual"], "≤", d["beta"])
    exact_check("finiteError_coarse", error[4], "<", coarse)
    upper.update(rhoPlus=rp, rhoMinus=rm, a_tail_bound=tail, delta_af_bound=finite,
                 rho_plus_unit=contraction[2], rho_minus_unit=contraction[3])

    vectors = {}
    for name in ("sigma", "order", "powerCoeff", "lagCoeff"):
        size, entries = match(r": Fin (\d+) → [ℚℕ] := !\[(.+)\]", explicit[name])
        vectors[name] = [str(rational(word)) for word in entries.split(",")]
        assert len(vectors[name]) == int(size)
    aggregate = sum(map(F, vectors["powerCoeff"]+vectors["lagCoeff"]))
    exact_sum = re.search(r"f40Rat 0 = ("+RAT+r")$", explicit["f40_zero_value"])
    assert exact_sum
    exact_check("f40_zero_value", aggregate, "=", rational(exact_sum[1]))
    def numeric_statements(decls):
        return {k: v for k, v in decls.items() if re.search(r"\d", v)}
    report = dict(atomic_source=path.name,
                  manifest_record_fields=["binder_or_clause", "lhs", "operator", "rhs"],
                  manifest_declarations=len(records), manifest_record_count=sum(map(len, records.values())),
                  verified_manifest={name: list(map(list, rows)) for name, rows in records.items()},
                  exact_rational_checks=exact_checks,
                  exact_rational_check_count=len(exact_checks),
                  numeric_check_scope="Directed interval bounds for the mod-36 hypotheses. Exact rational "
                                      "consequences and analytic theorem signatures are recorded separately.",
                  geometry=dict(period=36, shell_scale="sqrt(3)/2", shell_scale_squared="3/4", weight=str(weight), origin_end=str(origin_end),
                                tail_start=str(levels[-2]), tail_split=str(levels[-1]), origin_slope=str(slope)),
                  scalar_definitions={k: str(v) for k,v in d.items()},
                  actual_lean_curvature={k: str(v) for k,v in lean_err.items()},
                  atomic_declarations={key: atomic[key] for key in selected},
                  atomic_analytic_numeric_statements=numeric_statements({k:v for k,v in atomic.items() if k not in selected}),
                  columns={k:{str(x):str(y) for x,y in col.items()} for k,col in columns.items()},
                  derived={k:str(v) for k,v in dict(rhoPlus=rp, rhoMinus=rm, a_tail_bound=tail,
                                                    delta_af_bound=finite, finiteError_coarse=coarse, **remainders).items()},
                  explicit_certificate=dict(source="LJ2DExplicitCertSoundness.lean", coefficient_vectors=vectors,
                       coefficient_sum=str(aggregate), scope="Separate 47-coefficient power/Laguerre certificate; the global lower bound "
                             "assumes inversion and the two compact-domain inequalities in its statement.",
                       numeric_declarations=numeric_statements(explicit)))
    return dict(primary=primary, upper=upper, lower=lower, C_abs=d["C_abs"], errors=lean_err, report=report)


def transcription_checks(source, norms, beta, env, tails, nmax, origin, cells, amplitude,
                         exact_amplitude, endpoints, geometry):
    """Compare the current engine's exact endpoints directly to parsed Lean rationals."""
    primary, extra = {}, {}
    def compare(group, name, x, relation, limit):
        lo, hi = endpoints(x)
        if relation == "<":
            ok = hi < limit
        elif relation == ">":
            ok = lo > limit
        elif relation == "encloses":
            ok = lo <= limit <= hi
        else:
            ok = exact_amplitude == limit and lo <= limit <= hi
        if not ok:
            raise ArithmeticError(f"Lean transcription {name}: [{lo},{hi}] {relation} {limit} failed")
        group[name] = dict(relation=relation, rational=str(limit), endpoints=[str(lo), str(hi)], passed=True)

    values = dict(norms, beta=beta, betaResidual=beta, rhoPlus=norms["rho_plus"], rhoMinus=norms["rho_minus"],
                  rho_plus_unit=norms["rho_plus"], rho_minus_unit=norms["rho_minus"],
                  a_tail_bound=norms["a_tail_l1_bound"], delta_af_bound=norms["delta_af_l1_bound"],
                  originSlope=origin["min_JH_prime"], finite_norm_with_correction=nmax)
    for key, e in env.items():
        values.update({f"L_{key}": e["L"], f"T_{key}": e["T"], f"tail_curv_err_{key}": e["tail_curv_err"],
                       f"lean_tail_curv_err_{key}": e["tail_curv_err"]})
    for key, row in tails.items():
        values.update({f"rem_L_{key}": env[key]["L"], f"rem_T_{key}": env[key]["T"],
                       f"finite_norm_{key}": nmax, f"rem_tail_{key}": norms["a_tail_l1_bound"],
                       f"Vhat_{key}": env[key]["Vhat"], f"VW_{key}": row["VW"], f"K_rem_{key}": row["K_rem"],
                       f"sine_floor_{key}": row["sine_floor"], f"tail_ratio_{key}": row["ratio"]})
    for group, output, op in (("primary",primary,"<"), ("upper",extra,"<"), ("lower",extra,">")):
        for name, limit in source[group].items():
            compare(output, name, values[name], op, limit)
    compare(primary, "C_abs", amplitude, "=", source["C_abs"])
    compare(extra, "origin_slope_transfer", origin["min_JH_prime"], ">", 2*source["errors"]["0"])
    compare(extra, "origin_real_transfer", origin["JR_lo"], ">", source["errors"]["0"])
    geom = source["report"]["geometry"]
    for name in ("period", "shell_scale_squared", "weight"):
        compare(extra, name, geometry[name], "encloses", F(geom[name]))
    covered_to = F(geom["origin_end"])
    for seg, level, ur, uh in cells:
        left, right = map(F, seg.strip("[]").split(","))
        assert covered_to == left < right and F(level) <= left
        covered_to = right
        compare(extra, f"{seg}.UR", ur, ">", source["errors"][level])
        compare(extra, f"{seg}.UH", uh, ">", source["errors"][level])
    assert covered_to == F(geom["tail_start"])
    return dict(**source["report"], checks={**primary, **extra}, check_count=len(primary)+len(extra)), primary, extra


def pack(obj):
    if isinstance(obj, DIv):
        return [str(obj.lo), str(obj.hi)]
    if isinstance(obj, CDIv):
        return dict(re=pack(obj.re), im=pack(obj.im))
    raise TypeError(type(obj))


def main():
    if not __debug__:
        raise RuntimeError("run without -O: all certificate assertions are required")
    lean = lean_source(os.path.join(RESULTS, "..", "Lean", "LJMod36AtomicCert.lean"))
    lean_err = {k: q(v) for k, v in lean["errors"].items()}
    const, special = arithmetic_constants()
    short = ShortRange(const, special["gamma"])
    poly, Q, D, V, cols, wc, wd = atomic_data()
    ops, env = norms_and_curvature(Q, D, V, cols, wc, wd)
    R, R0 = collocation(Q, D, V, cols)
    a1, a2, solves = finite_and_tail(short, Q, D, R, R0, ops)
    for key, e in env.items():
        e["tail_curv_err"] = e["L"]*ops["delta_af_l1_bound"]+e["T"]*ops["a_tail_l1_bound"]
        e["lean_tail_curv_err"] = lean_err[key]
        assert e["tail_curv_err"].hi < lean_err[key].lo
    tails, nmax = barriers(short, Q, env, ops, solves)
    atomic = AtomicTaylor(V, cols, a1, a2)
    origin = origin_proof(short, atomic, env["0"]["tail_curv_err"])
    assert origin["min_JH_prime"].lo > 2*lean_err["0"].hi and origin["JR_lo"].lo > lean_err["0"].hi
    # The exact collocation equations give vanishing finite jets at the
    # nonzero finite shells. Cross-check their numerical evaluations.
    for n in FIN:
        val, wt = short.jets(q(n), h, 1)
        for j in range(2):
            ar, ah = atomic.at(q(n), j)
            assert overlap(val[j]-ar, ZERO) and overlap(wt[j]+ah, ZERO)
    records = []
    for m, l, r, k in CELLS:
        e = env[k]["tail_curv_err"]
        row = half_cell(short, atomic, m, l, r, e, (lean_err[k].hi, lean_err[k].hi))
        records.append(row)
        print(f"{row['seg']:>14} {row['boxes']:3}  UR >= {row['iv_min_UR'].lo/S:.10g}  "
              f"UH >= {row['iv_min_UH'].lo/S:.10g}  ratio {row['ratio'].lo/S:.9g}", flush=True)
    assert len(records) == 14 and F(CELLS[0][1]) == F(1,25) and F(CELLS[-1][2]) == F(29,2)
    assert all(F(a[2]) == F(b[1]) for a, b in zip(CELLS, CELLS[1:]))
    report, primary, extra = transcription_checks(
        lean, ops, ops["norm_A"]+ops["norm_C"], env, tails, nmax, origin,
        [(r["seg"], cell[-1], r["iv_min_UR"], r["iv_min_UH"]) for r, cell in zip(records, CELLS, strict=True)],
        CABS, CABS_RATIONAL, lambda x: (F(x.lo, S), F(x.hi, S)),
        geometry={"period": PI/KAPPA, "shell_scale_squared": B_GEOM**2, "weight": h})
    result = dict(lean_source_transcription=report, precision_bits=P, enclosure_encoding="[lower_integer, upper_integer] times 2^-200",
                  scope="Numerical operator and barrier hypotheses. Analytic Fourier/Poisson identities "
                        "and the conditional Lean theorem are separate inputs.",
                  operator_norms_meaning="Intervals enclose the evaluated majorant formulas for B,C,A,D,"
                                         "KTV,W and both actual finite inverse norms.",
                  cell_result_meaning="Certified lower bounds valid on each full closed half-cell. "
                                      "Near a shell use the second-derivative integral; away use the MVT. "
                                      "Both origin normalizations are checked on [0.04,0.5].",
                  fixed_rationals={"c10": "12471189/1000000", "c20": "12471189/1000000",
                                   "C1": "-116604/1000000", "C2": "116604/1000000"},
                  constants=const, special_functions=special, operator_norms=ops, neumann=solves,
                  spectra=dict(P=poly, Q=Q, D=D, V=V, Mc={n: c for n, (c, _) in cols.items()},
                               Md={n: d for n, (_, d) in cols.items()}, Wc=wc, Wd=wd),
                  finite_coeffs_a1=a1, finite_coeffs_a2=a2, curvature=env, lean_checks=primary,
                  supplemental_lean_checks=extra, tail_145_23=tails["14.5"], tail_23_inf=tails["23"],
                  origin_004=origin, half_cells=records, total_half_cell_boxes=sum(r["boxes"] for r in records),
                  global_min_safety_ratio=vmin([origin["ratio"]]+[t["ratio"] for t in tails.values()]
                                               +[r["ratio"] for r in records]))
    result["reference_crosscheck"] = reference_checks(result, short, atomic)
    result["all_checks_passed"] = True
    result["verification_elapsed_ns"] = time.monotonic_ns()-STARTED_NS
    result["elapsed_sec"] = result["verification_elapsed_ns"]/10**9
    path = os.path.join(RESULTS, "23_independent_dyadic_crosscheck.json")
    with open(path, "w", encoding="utf-8") as f:
        json.dump(result, f, default=pack, indent=2)
        f.write("\n")
    cross = result["reference_crosscheck"]
    print(f"PASS  {len(primary)} primary and {len(extra)} supplementary Lean interval checks, "
          f"{report['exact_rational_check_count']} exact rational checks, "
          f"{cross['rounding_bin_overlap_count']} reference overlaps, {cross['strong_endpoint_checks']} binary64 "
          f"and {cross['directed_decimal_checks']} decimal strong-endpoint checks, "
          f"{result['total_half_cell_boxes']} finite boxes, {(time.monotonic_ns()-STARTED_NS)/1e9:.3f} s", flush=True)


if __name__ == "__main__":
    main()
