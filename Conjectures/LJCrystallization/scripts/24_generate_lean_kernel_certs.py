#!/usr/bin/env python3
"""Propose integer tables for LJOperatorNumericCert.lean using Python 3 -B.

The input endpoints are read from the imported Lean modules. No proof
terms or acceptance conditions are generated. All tables can be discarded
and recomputed. Each reference from the certificate is checked in Lean.
"""
import math
import re
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "Lean"
S = 2**160
RES = [0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]
FIN = RES[1:11]
TAIL = [r+36 if r < 25 else r for r in RES]


class R:
    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __repr__(self):
        return f"⟨{self.lo}, {self.hi}⟩"

    def __neg__(self):
        return R(-self.hi, -self.lo)

    def __add__(self, b):
        return R(self.lo+b.lo, self.hi+b.hi)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        p = [i*j for i in (self.lo, self.hi) for j in (b.lo, b.hi)]
        return R(min(p)//S, max(p)//S+1)

    def div(self, n):
        return R(self.lo//n, self.hi//n+1)

    def inv(self):
        return R(S*S//self.hi, S*S//self.lo+1)

    def __abs__(self):
        return R(max(0, self.lo, -self.hi), max(self.hi, -self.lo))

    def widen(self, n):
        return R(self.lo-n, self.hi+n)

    def __pow__(self, n):
        p = one
        for _ in range(n):
            p = p*self
        return p

    def mid(self):
        return (self.lo+self.hi)//2


def pt(x):
    return R(x*S, x*S)


def rat(n, d):
    return pt(n).div(d)


zero, one = pt(0), pt(1)


class C:
    def __init__(self, x, y=zero):
        self.x, self.y = x, y

    def __repr__(self):
        return f"⟨{self.x}, {self.y}⟩"

    def __neg__(self):
        return C(-self.x, -self.y)

    def __add__(self, b):
        return C(self.x+b.x, self.y+b.y)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        return C(self.x*b.x-self.y*b.y, self.x*b.y+self.y*b.x)

    def div(self, n):
        return C(self.x.div(n), self.y.div(n))

    def conj(self):
        return C(self.x, -self.y)

    def widen(self, n):
        return C(self.x.widen(n), self.y.widen(n))

    def __abs__(self):
        s = self.x*self.x+self.y*self.y
        return R(math.isqrt(max(0, s.lo)*S), math.isqrt(s.hi*S)+1)


I = C(zero, one)
src = "\n".join((LEAN / name).read_text() for name in ("LJEwaldConstants.lean", "LJEwaldData.lean"))
kernel = (LEAN/"LJKernelIV.lean").read_text()


def read_boxes(name, source=src):
    fragment = source.split("def "+name+" ", 1)[1].split("def ", 1)[0]
    return [R(int(x), int(y)) for x, y in re.findall(r"⟨(-?\d+),\s*(-?\d+)⟩", fragment)]


pi = read_boxes("piBox", kernel)[0]
b, c, kap, cp, cn = (read_boxes(n+"Box")[0] for n in
                     ("bGeom", "cScale", "kappa", "Cpos", "Cneg"))
h, H = rat(17, 50), rat(27, 50)
Q, D = (read_boxes(n+"BoxData") for n in ("Q", "D"))
pairs = iter(read_boxes("rootsBoxData"))
roots = [C(x, y) for x, y in zip(pairs, pairs)]
levels = [rat(n, 2) for n in (0, 2, 4, 24, 29, 46)]


def taylor(x, u, k):
    term = result = u
    for i in range(1, 27):
        term = (term*x).div(i)
        result = result+term
    result = result.widen(1)
    for _ in range(k):
        result = result*result
    return result


def exp(x, k=12):
    return taylor(x.div(2**k), one, k)


def cis(x):
    q = (x.mid()+pi.mid())//(2*pi.mid())
    return q, taylor(C(zero, x-pt(2*q)*pi).div(32), C(one), 5)


def waves(k, v, t):
    den = k**2+t**2
    X = rat(4, 3)*den.inv()
    lam = (C(k)+I*C(t))*C((b*den).inv())
    zeta = -C(t)*C(X)+I*C(k*X-v)
    return X, lam, zeta, I*C(pi)*zeta, C(pi*(v-k), pi*t)


def polynomial(rs):
    # Two trailing exact zeros handle the negative indices of the shifts.
    p = [C(one)]+[C(zero)]*30
    for r in reversed(rs):
        z = roots[r]
        p = p[:31]+[C(zero)]*2
        p = [-z*u+C(pt(2))*p[i-1]-z.conj()*p[i-2] for i, u in enumerate(p[:31])]
    return p


def raw(a):
    # The split preserves small enclosures in the middle coefficients.
    rs = [r for r in RES if r != a]
    left = polynomial(rs[::2])
    right = polynomial(rs[1::2])
    p = [sum((x*right[i-j] for j, x in enumerate(left) if 0 <= i-j < len(right)),
             C(zero)) for i in range(31)]
    if a is None:
        return [p]
    p += [C(zero)]*2
    return [[C(pt(4)*(kap**2))*p[i-1] for i in range(31)],
            [I*C(kap)*(roots[a]*p[i]-roots[a].conj()*p[i-2]) for i in range(31)]]


def scaled(n, steps, x):
    if not steps:
        inv = x.inv()
        p = R(0, inv.hi)
        for j in reversed(range(n, n+94)):
            p = (one-pt(j)*p)*inv
        return p
    z = x.div(16)
    q = zero
    for i in range(8):
        d = 17+2*i
        e = one
        b0 = rat(1, d)
        total = (b0+b0).div(1)
        for j in range(1, 82):
            e = (e*z).div(j)
            b0 = (e+b0).div(d)
            if j % 2 == 0:
                total = total+(b0+b0).div(j+1)
        q = q+(exp(-z, 6)**(2*i+1))*total.widen(2*(1+abs(b0).hi))
    for j in range(1, n):
        q = (one-exp(-x, 10).div(2**j)-x*q).div(j)
    return q+(exp(-x, 10)*scaled(n, steps-1, x+x)).div(2**(n-1))


def vs(n, x):
    v = one*x.inv()
    for j in range(1, n+1):
        v = (one+pt(j)*v)*x.inv()
    return v


def targets(i):
    t = pt(FIN[i])
    x = c*t
    steps = next(k for k in range(6) if 2**k*x.lo >= 100*S)
    weight = exp((pi*H-c)*t)
    es = {n: scaled(n, steps, x) for n in (2, 3, 5, 6)}
    def jet(a, b0):
        y = weight*a
        dy = weight*(pi*H*a-c*b0)
        return [y*Q[i+1].inv(), (dy-D[i+1]*y)*Q[i+1].inv()]
    v = jet(cp*vs(5, x)-cn*vs(2, x), cp*vs(6, x)-cn*vs(3, x))
    w = jet(cp*es[6]-cn*es[3], cp*es[5]-cn*es[2])
    return v, [-u for u in w], steps


def solve(mat, rhs):
    # Gauss-Jordan only proposes a dyadic matrix and solution centre.
    aug = [[x.mid() for x in row]+[S*int(i == j) for j in range(20)]
           for i, row in enumerate(mat)]
    for j in range(20):
        p = max(range(j, 20), key=lambda i: abs(aug[i][j]))
        aug[j], aug[p] = aug[p], aug[j]
        pivot = aug[j][j]
        aug[j] = [x*S//pivot for x in aug[j]]
        for i in range(20):
            if i != j:
                k = aug[i][j]
                aug[i] = [x-y*k//S for x, y in zip(aug[i], aug[j])]
    u = [row[20:] for row in aug]
    mid = [sum(x*y.mid() for x, y in zip(row, rhs))//S for row in u]
    def mul(row, col):
        return sum((x*R(y, y) for x, y in zip(row, col)), zero)
    residual = sum(abs(y-mul(row, mid)).hi for y, row in zip(rhs, mat))
    err = max(sum(abs(pt(int(i == j))-mul(row, col)).hi for i, row in enumerate(mat))
              for j, col in enumerate(zip(*u)))
    norm = max(sum(map(abs, col)) for col in zip(*u))
    print("candidate", norm/S, "matrix residual", err, "solution residual", residual,
          "inverse interval width", 2*norm*err/(S*S-err*err))
    return u, mid, norm, err, residual


def main():
    tables = []
    def vector(name, data, ty="RI"):
        tables.append(f"def {name} : List {ty} :=\n  ["+",\n   ".join(map(str, data))+"]\n")
    def grid(name, data, ty="RI"):
        for i, row in enumerate(data):
            vector(name+str(i), row, ty)
        names = [name+str(i) for i in range(len(data))]
        vector(name, names, f"(List {ty})")
    def triples(k, v):
        return [waves(k, v, rat(j, 18)) for j in range(16)]
    w = [triples(H, h), triples(h, h), triples(h, H)]
    for n, ty, j in [("xData", "RI", 0), ("lamData", "CI", 1), ("zetaData", "CI", 2),
                     ("rateData", "CI", 3), ("directData", "CI", 4)]:
        grid(n, [[z[j] for z in family] for family in w], ty)
    for n, j in [("lamNorm", 1), ("rateNorm", 3)]:
        grid(n, [[abs(z[j]) for z in family] for family in w])
    def psi(z, nodes, periodic):
        _, lam, _, rate, _ = z
        per = sum(((one+abs(D[RES.index(n % 36)])+abs(rate))*exp(rate.x)**n*
                   Q[RES.index(n % 36)].inv() for n in nodes), zero)
        total = abs(lam)*per
        return total*(one-exp(rate.x)**36).inv() if periodic else total
    grid("psiData", [[psi(z, TAIL if i < 2 else FIN, i < 2) for z in family]
                     for i, family in enumerate(w)])
    def curv(s, z, direct):
        _, lam, _, rate, source = z
        if direct:
            return abs(source)**2*exp(source.x*s)
        return (abs(rate)**2*abs(lam))*exp(rate.x*s)
    grid("directNorm", [[abs(z[4]) for z in w[0]]])
    for name, i, direct in [("da", 0, True), ("db", 0, False), ("hat", 1, False)]:
        grid(name, [[curv(s, z, direct) for z in w[i]] for s in levels])
    columns = [col for a in RES[:11]+[None] for col in raw(a)]
    grid("atoms", columns, "CI")
    grid("atomNorm", [[abs(z) for z in col] for col in columns])
    turns, values, rows = [], [], []
    # High-damping rows for the raw C/D columns and low-damping rows for P.
    for k in (H, h):
        for i, n in enumerate(FIN):
            rot, val, der = [], [], []
            for j in range(31):
                _, lam, _, z, _ = waves(k, H, rat(j-15, 18))
                q, fac = cis(z.y)
                base = C(exp(z.x))*fac
                power = C(one)
                for _ in range(n):
                    power = power*base
                f = lam*power
                rot.append(q)
                val.append(f)
                der.append(f*(C(D[i+1])-z))
            if not i:
                turns.append(rot)
            values.append(val)
            if k is H:
                rows.extend([[-u for u in val], der])
            else:
                rows[2*i].extend([-u for u in val])
                rows[2*i+1].extend(der)
    grid("turns", turns, "ℤ")
    grid("values", values, "CI")
    def entry(i, j):
        row = rows[i][:31] if j < 22 else rows[i][31:]
        return sum(((x*y).x for x, y in zip(row, columns[j])), zero)*Q[i//2+1].inv()
    r20 = [[entry(i, j) for j in range(2, 22)] for i in range(20)]
    r0 = [[entry(i, j) for j in (0, 1, 22)] for i in range(20)]
    grid("matrix", r20)
    grid("fixed", r0)
    jets = [targets(i) for i in range(10)]
    vector("steps", [v[2] for v in jets], "ℕ")
    y1, y2 = ([x for v in jets for x in v[j]] for j in (0, 1))
    vector("y1", y1)
    vector("y2", y2)
    mids, radii = [], []
    for plus in [True, False]:
        b0 = rat(12471189 if plus else 116604, 10**6)
        rhs = [pt(2)*b0*r[0 if plus else 2]+a+(b1 if plus else -b1)
               for a, b1, r in zip(y1, y2, r0)]
        mat = [[pt(int(i == j))+(-x if plus else x) for j, x in enumerate(row)]
               for i, row in enumerate(r20)]
        u, mid, norm, err, residual = solve(mat, rhs)
        suffix = "Plus" if plus else "Minus"
        grid("u"+suffix, u, "ℤ")
        vector("mid"+suffix, mid, "ℤ")
        for name, number in zip(["norm", "error", "residual"], [norm, err, residual]):
            tables.append(f"def {name}{suffix} : ℤ := {number}\n")
        radii.append(residual*(17 if plus else 4))
        mids.append(mid)
    for j in (1, 2):
        z = [rat(12471189, 10**6)]+[R(p, p).widen(radii[0])+(R(m, m).widen(radii[1])
                if j == 1 else -R(m, m).widen(radii[1])) for p, m in zip(*mids)]
        boxes = [z[0]]+[x.div(2) for x in z[1:]]
        print("a", j, "width", max(x.hi-x.lo for x in boxes)/S, "norm",
              sum(abs(x).hi for x in boxes)/S)
        vector("a"+str(j), boxes)
    # Positive absolute first-period targets and their geometric continuation.
    def absolute(i, n):
        t = pt(n)
        x = c*t
        def e(j):
            return scaled(j, int(n < 28), x)
        def bound(p, q):
            return exp(-(c-pi*h)*t)*((one+abs(D[i])+pi*h)*p+c*q)*Q[i].inv()
        return (bound(cp*vs(5, x)+cn*vs(2, x), cp*vs(6, x)+cn*vs(3, x))+
                bound(cp*e(6)+cn*e(3), cp*e(5)+cn*e(2)))
    y = sum((absolute(i, n) for i, n in enumerate(TAIL)), zero)
    yt = y*(one-exp(-(c-pi*h)*pt(36))).inv()
    print("YTBox", yt, "upper", yt.hi/S, "width", (yt.hi-yt.lo)/S)
    (LEAN/"LJOperatorWitnessData.lean").write_text(
        "import Conjectures.LJCrystallization.Lean.LJKernelIV\n\n-- Integer candidates from scripts/24_generate_lean_kernel_certs.py\n"
        "open LJKernelIV\nnamespace LJOperatorNumericCert.Data\n\n"+
        "\n".join(tables)+"\nend LJOperatorNumericCert.Data\n")


if __name__ == "__main__":
    main()
