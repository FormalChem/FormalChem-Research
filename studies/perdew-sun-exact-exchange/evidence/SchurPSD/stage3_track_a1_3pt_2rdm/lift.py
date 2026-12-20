"""Projection of two sets of continuous triangle moments to pair energies.

All statements in this module concern finite-rank projections, I finite and
positive. Use the full triangle pushforwards of s=Re(Pxy Pyz Pzx) and D3
separately. The normalizing scale of the pushforward can be max(a_x,a_y,a_z):
multiply the measure by that scale/I before taking the scale quotient and
divide every degree-one test function by the same scale. Marginalizing s
against ANY (integrable) directed two-point function lambda gives exactly
int lambda q/I. There is no corresponding N-free constraint on D3.

1. Nonseparable geometric tests. At scale sigma, take a translated, uniformly
rotated triangle with sides 1,l,k divided by sigma. Integrate dx sigma^4
dlog(sigma)/I and independent uniform l,k inside the triangle region. In
Lebesgue xyz coordinates the weight is sigma^10/(8*pi^2*l*k*dl*dk)
where dl,dk are the interval lengths. On the all-marked event divide by
rho_x*rho_y*rho_z to pair with D3. Thus W3 is nonnegative, nonseparable and
homogeneous of degree 1. All marked densities are bounded away from 0 in
units of sigma. Every term has finite integral bounded by the vertex costs.

Write A,B,C for flags on x,y,z (center window A and endpoint window B=C),
p_ij=|Pij|^2/(rho_i rho_j), r=s/(rho_x rho_y rho_z); use 0 in vacuum.
For a maximization, add nonnegative slack to gain minus cap. On ABC add

    1-pxy-pxz-pyz+2r                      (D3 multiplier +W3)
    (1+L)*pyz+1/(4L)-2r                   (Jordan bound, multiplier +W3).

The second follows from the top eigenvalue (p+sqrt(p))/2 of the Jordan
product of two rank-one unit orbital projectors; complete the square.
This cancels the free signed ring coefficient EXACTLY. Off ABC use p<=1.
No PSD assertion about a point kernel's complement occurs here.

2. Anchored moments. Sample x with law a_x rho_x dx/I, write v the unit
occupied-space vector at x. A_i=P 1_{region i(x)} P on ran P. Disjoint
local shells plus the entire complement partition R^3. Use
   m_i=E l_i, l_i=<v,A_i v>, d_i=Tr A_i, b_ij=Tr A_i A_j,
   C_ij=E Re<v,A_i A_j v>,   C 1 = m,
   D_ij=E[d_i d_j-l_i d_j-l_j d_i-b_ij]+2 C_ij >= 0  (local i,j).
D is a separate moment table. Its tests are a_x 1_i(x,y)1_j(x,z), never
applied to the complement. The multiplier of C1-m is free real. With
the Frobenius inner product the ring coefficient is
   2 W + sym(lambda 1^T) + U - V
for D>=0, C1=m, C-K>=0 and diag(m)-C>=0, respectively (before
other constraints). Concretely take W_ii=1 on one local shell and add
2 sum_{j!=i} C_ij >= 0 (the cross sum equals m_i-C_ii by P^2=P,
the left-hole Gram of B_i). Choose lambda_i=-2. This gives exactly
  D_ii + 2 sum_{j!=i} C_ij - 2((C 1)_i-m_i)
     = E[d_i^2-2 l_i d_i-b_ii] + 2 m_i >= 0.
Individual C_ij need not be nonnegative. The physical pass checks both
forms. Arbitrary nonseparable W cannot be canceled by lambda alone.
Here these constraints are projected by analytic primal
extension, not by treating the signed ring as positive.

B_i(y,x)=sqrt(a_x) 1_i(x,y) P(y,x). Sum B_i=P sqrt(a). Each squared
HS norm is m_i I <= I. C is the Gram of PB_i, K of PB_iP (real parts,
normalized by I). Require K>=0, C-K>=0, diag(m)-C>=0 as quadratic
forms, and 1^T K 1=h=int sqrt(a_x a_y) q/I. Test also the cross Gram
with (I-P)sqrt(a)P, using b_i=int sqrt(a_x a_y) 1_i q/I. Its cross terms
against (I-P)B_i are b_i-(K1)_i. All these quantities are gauge invariant.

Q/G/T1/T2 local probes use three orthogonal modes 1_i P(.,x) /
sqrt(rho_x), padded to unit length with private vacuum modes.
l_i<=1 follows by contraction and l_i<=d_i<=cap_i by volume, independently of rank. The Slater
compression has entries <v,A_i A_j v>, NOT P(x_i,x_j).
The code below also evaluates all its CAR Gram matrices.

Exact projection for THIS finite anchored outer relaxation: retain m_i and
b_i for the pair coupling, with sum m=1, m_i<=cap_i on local shells.
Set A_i=m_i vv* on the probes, d_i=l_i=m_i including a residual region;
this is a moment assignment, not a spatial realization. Then b_ij=m_i m_j,
D=0, C=mm^T, K=h C. C-K=(1-h) C>=0. The joint remaining Gram is the
covariance of (sqrt(a_y/a_x),onehot(i)) under a_x q dx dy/I since its
first squared moment is 1 by symmetry. The local padded compression has
rank <=1 and trace sum m_i^2 <= sum m_i. The corrected block bound
holds if applicable (Q_local<=1 in this assignment). Thus these anchored
tests project exactly to the caps, with NO other claimed gain. The separate
geometric tests use only the displayed linear combinations, not a complete
five-variable moment reconstruction.
"""
from itertools import combinations
import numpy as np

# Both shape intervals have positive width. The short sides are 1 and l.
SHORT = (0.995, 1.005)
LONG = (1.970, 1.990)
assert LONG[1] < 1+SHORT[0] and LONG[0] > max(abs(1-s) for s in SHORT)

# Each setting gives three disjoint regions and one residual region.
SHELLS = (
    ((0., .30, .55, .76), 0., 1.),
    ((0., .16, .40, .62), .68, 1.30),
    ((0., .10, .25, .40), 1., 2.),
)
# Lower bounds on a_y/a_x are inclusive. Upper bounds also inclusive.
# The different settings are separate relaxations.
WINDOWS = [(.064, .070), (.249483952742, .281292371236),
           (.399174324387, .450067793978)]
WINDOWS += [(float(a), float(a*f)) for f in (1.14, 1.45, 2.)
            for a in np.geomspace(.055, .9, 12)]


def mark_specs():
    for i, A in enumerate(WINDOWS):
        for j, B in enumerate(WINDOWS):
            if i == j or (i, j) in ((1, 2), (2, 1)) or (
                    i >= 3 and j >= 3 and abs(i-j) in (1, 3) and
                    (i-3)//12 == (j-3)//12):
                for L in (.60, 1.25, 3.):
                    yield A, B, L


def mark_slack(a, b, c, p, L):
    h = 1/(8*L)
    return (a+h*(b+c)-a*b*p[0]-a*c*p[1]
            -(h*(b+c)-(L+2*h)*b*c)*p[2])


def geometric(t, u):
    """Analytic marginalization. Each oriented edge contributes half the sum
    over the two endpoint orderings. Integrate ell^4 on the intersection
    of the two mark windows, keeping singleton-mark terms even in vacuum
    (where p=0). The weight is theta^3*price in fit.py.
    """
    # For fixed theta every flag vanishes near the zero-radius endpoint.
    pref = np.divide(1., 2*np.pi*u**6*t**3, out=np.zeros_like(u), where=u > 0)

    def edge(A, B, interval):
        lo = u/A[1]
        hi = u/A[0]
        if B is not None:
            lo = np.maximum(lo, t*u/B[1])
            hi = np.minimum(hi, t*u/B[0])
        if interval is None:
            return ((lo < 1) & (hi >= 1)).astype(float)
        l, h = interval
        return np.maximum(np.minimum(hi, h)**5-np.maximum(lo, l)**5, 0)/(5*(h-l))

    def cost(x):
        return (x[0]**-4-x[1]**-4)/4

    endpoint = {}
    for B in WINDOWS:
        one = edge(B, None, LONG)
        l, h = LONG
        other = np.maximum(np.minimum(t*u/B[0], h)**5 -
                           np.maximum(t*u/B[1], l)**5, 0)/(5*(h-l))
        endpoint[B] = one+other, edge(B, B, LONG)
    rows = []
    for A, B, L in mark_specs():
        h = 1/(8*L)
        short = sum(edge(A, B, x)+edge(B, A, x) for x in (None, SHORT))/2
        singles, both = endpoint[B]
        rows.append(pref*(short+h*singles-(L+2*h)*both)/(cost(A)+2*h*cost(B)))
    return np.array(rows)


def shell_index(scale_ratio, radius, setting):
    edges, low, high = setting
    idx = np.searchsorted(edges[1:], radius, side="right")
    return np.where((scale_ratio >= low) & (scale_ratio <= high), idx, 3)


def capacity(setting):
    edges, _, high = setting
    return 4*np.pi/3 * np.diff(np.array(edges)**3) * high**3


def anchored(t, u, setting):
    # Both directions in each pair, with anchor weights a_x and sqrt(a_x a_y).
    high = shell_index(t, u, setting)
    low = shell_index(1/t, t*u, setting)
    H = np.eye(4)[high].T
    L = np.eye(4)[low].T
    return u*(H+t*L), u*np.sqrt(t)*(H+L)


def projected(t, u):
    return np.vstack([*(anchored(t, u, s)[0][:3] / capacity(s)[:, None]
                        for s in SHELLS), geometric(t, u)])


def mineig(G):
    return float(np.linalg.eigvalsh((G+G.conj().T)/2)[0])


def gram_slacks(m, cross, C, K):
    h = K.sum()
    covariance = np.zeros((5, 5))
    covariance[0, 0] = 1-h
    covariance[0, 1:] = covariance[1:, 0] = cross-K.sum(1)
    covariance[1:, 1:] = np.diag(m)-C
    return dict(T4=mineig(K), T3_minus_T4=mineig(C-K),
                left_holes_and_adjoint=mineig(covariance))


def block_slack(d, b):
    Q = sum(d)
    if not (1 <= Q <= 2):
        return None
    return float(np.prod(d)+np.prod(1-d)+(d@d-np.trace(b))/2-np.triu(b, 1).sum())


def car(G):
    """Real natural basis, Slater probabilities. Unitary change of modes
    acts by unitary exterior/tensor representations on the complete banks.
    The anticommutator uses reversed order for its second Gram.
    """
    lam = np.linalg.eigvalsh(G)
    if lam[0] < -2e-8 or lam[-1] > 1+2e-8:
        raise ValueError(("invalid L2 compression", lam))
    lam = np.clip(lam, 0., 1.)
    occ = (np.arange(8)[:, None] >> np.arange(3)) & 1
    pr = np.prod(np.where(occ, lam, 1-lam), axis=1)
    a = np.zeros((3, 8, 8))
    for i in range(3):
        for j in range(8):
            if occ[j, i]:
                a[i, j ^ (1 << i), j] = (-1)**sum(occ[j, :i])

    def gram(bank):
        V = (bank*np.sqrt(pr)).reshape(len(bank), -1)
        return V @ V.T

    def anti(bank):
        return gram(bank)+gram(bank.transpose(0, 2, 1)).T

    pairs = np.array([a[i]@a[j] for i, j in combinations(range(3), 2)])
    ph = np.array([x.T@y for x in a for y in a])
    mixed = np.array([x.T@y for x in pairs for y in a])
    banks = dict(P=gram(pairs), Q=gram(pairs.transpose(0, 2, 1)), G=gram(ph),
                 T1=anti(np.array([a[0]@a[1]@a[2]])), T2=anti(mixed))
    return {key: mineig(mat) for key, mat in banks.items()}


def extension(t, u, energy):
    """Explicit completion of the anchored relaxation. Total row
    mass must equal one. No completion is asserted
    on subnormalized measures. The optimization uses row equality.
    """
    out = []
    for setting in SHELLS:
        M, J = anchored(t, u, setting)
        m, cross = M @ energy, J @ energy
        C = np.outer(m, m)
        K = cross.sum()*C
        cap = capacity(setting)
        b = C[:3, :3]
        D = b-b-b-b+2*b
        g = m[:3]
        out.append(dict(m=m.tolist(), cross=cross.tolist(), signed_ring=C.tolist(),
                        determinant=D.tolist(), T4=K.tolist(),
                        row_error=float(abs(m.sum()-1)),
                        contraction_error=float(np.max(abs(C.sum(1)-m))),
                        volume_slack=float(min(cap-m[:3])),
                        block_slack=block_slack(m[:3], b),
                        hadamard=gram_slacks(m, cross, C, K),
                        car=car(np.outer(g, g))))
    return out

