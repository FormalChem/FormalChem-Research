"""Constructive vector-valued shell certificate. Arithmetic uses integers and
Fractions only. Normalization follows non_gram_obstruction/verify.py.

For shell i let a_i=z_i/den, v_i a rational unit vector fixed on its group,
R_ij=<v_i,v_j> in [0,1]. Write S_i=integral a_i^3 / pi and I_i=a_i S_i
(integrals over shell i). Put I=sum I_i, N=sum R_ij I_i S_j,
lambda^3=I/(pi N), b_i=lambda a_i, f_i=G_t*(b_i^3 1_i),
c=(1-eps)/(pi lambda^4 I). For each unordered pair b_i>=b_j assign
  theta=b_j/b_i, p_theta(u) += c R_ij (b_i/b_j^3) (f_i*f_j)(u/b_i).
Diagonal pairs i=j get half. Add w/[pi^2(1+u^2)^2] to p_1.
All densities are nonnegative. The map includes coincident ratios by summation.

Use radial dnu(k)=k^2 dk/(2 pi^2), Fourier convention exp(-i q.x).
phat_ij(k)=c R_ij b_i^4/b_j^3 fhat_i(b_i k) fhat_j(b_i k).
Define T_omega psi(q)=sum v_i b_i^(-1+i omega) fhat_i(q) psi(q/b_i).
Expanding and substituting q=b_i k gives K_omega=c T_omega^* T_omega
 + 2w exp(-k) as an operator on all radial L2, since each forward term is
 theta^(2+i omega) phat_ij(k) psi(k/theta) and the reverse is its adjoint
 (theta^(5-i omega) phat_ij(theta k) psi(theta k)). All sums are finite,
 dilations bounded, transforms bounded and absolutely integrable by heat.
The same squares take the constant input 1 in their form domain by cutoff.
Their norm squared d=2 sum theta^2 cos(omega log theta) p_theta(0)
 <= M(0), since 2 theta^2 <= 1+theta^4. Polarization yields B=K_omega 1,
 so |<B,psi>|^2 <= d <psi,K_omega psi>. This completes the contact
 for every character, hence for every normalized positive mixture.

A=c pi^2 lambda^7 N+2w=1-eps+2w. For any |z|=r the shell marginal is
 c sum_i b_i int f_i(x) sum_j R_ij f_j(x-z/b_i)/b_j^3 dx
 <= c sum_i b_i int f_i = 1-eps by G_t*1_ball<=1. Add at most 2w/pi^2.
With rho=sum v_i a_i^3 1_i, E=c lambda^6 D(G_t*rho)+2w/pi,
D=1/2 int int <rho(x),rho(y)>/|x-y|. By 1-exp(-2t q^2)<=2t q^2
the heat loss is between 0 and 4 pi t ||rho||_2^2. The Poisson law uses
Fourier multiplier exp(-k). Integrate the reduced inequality divided by u
against 4 pi u^2 p_theta du. The g terms give M via r=theta u, the alpha
term gives A, and each regular Fourier term is >= -its contact by the
completed square. Thus E <= alpha+c0+4 pi int u h, for the full M1 dual.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import lcm
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'stage4_probe_m1_infimum'))
from exact_lower import integral, pi_range, decimal, cube

SOURCE = '../m1_beyond/non_gram_obstruction/witness.json'
EPS, T, W = F('1e-25'), F('1e-29'), F('1e-27')
REF = 2**24
POINTS = [(4411,0),(1363,4195),(-3569,2593),(-3569,-2593),(1363,-4195)]


def require(condition, name):
    if not condition:
        raise ValueError(name)


def gram():
    # Rank-three, nonnegative, not a sum of entrywise-positive vector squares.
    # For x>=0 on C5, sum_edges x_i x_j <= (sum x)^2/4: merge nonadjacent
    # positive weights onto the endpoint of larger neighbor sum until a clique.
    # This linear test separates the *coefficient matrix*, not all possible
    # alternative representations of the projected pair measure.
    V = [(F(1), F(0), F(0))]
    d = 10000
    for x,y in POINTS:
        r = x*x+y*y
        V.append(tuple(F(a, d*d+r) for a in (d*d-r,2*x*d,2*y*d)))
    R = [[sum(x*y for x,y in zip(u,v)) for u in V] for v in V]
    require(all(0 < x <= 1 for row in R for x in row) and
            all(row[i] == 1 for i,row in enumerate(R)), 'unit nonnegative Gram')
    gap = 4*sum(R[1+i][1+(i+1)%5] for i in range(5))-sum(sum(r[1:]) for r in R[1:])
    require(gap>0, 'C5 witness')
    return R, gap


def segment(a, l, lo, hi, r):
    # Lagrange interpolant at four consecutive cell centers. b in (0,h)
    # is the position between centers l and l+1, in units of 1/(4r).
    x,y,z,v = a[l+1:l+5]
    h = 4*r

    def mark(b):
        return (-x*b*(b-h)*(b-2*h)+3*y*(b+h)*(b-h)*(b-2*h)
                -3*z*(b+h)*b*(b-2*h)+v*(b+h)*b*(b-h))

    # Derivative in Bernstein form, on the entire center-to-center interval.
    d0 = -2*x-3*y+6*z-v
    d2 = x-6*y+3*z+2*v
    d1 = 18*(z-y)-d0-d2
    require(max(d0,d1,d2)<=0 or l==-1, 'monotone cubic')
    if l==-1:
        require(x==v and y==z and y>x,'even central interpolant')
    require(mark(2*hi-1-2*r-4*r*l)>0, 'positive labels')
    s = 0
    rows = []
    # On each segment t=z^3 has degree 9, prefix mass degree 12.
    # Newton self-energy increment has degree <=22. Summation by forward
    # differences is exact including when the interval has <23 subcells.
    for j in range(lo,lo+23):
        q = mark(2*j+1-2*r-4*r*l)
        t = q**3
        mass = t*((j+1)**3-j**3)
        shell = t*(2*j+1)
        D = 5*(s-t*j**3)*shell+2*t*t*((j+1)**5-j**5)
        rows.append((mass, mass*q, mass*t, shell, D))
        s += mass
    return tuple(integral(list(col),hi-lo) for col in zip(*rows))


def join(a,b):
    # D cross term: inner mass times outer Newton potential.
    return tuple(a[i]+b[i] for i in range(4))+(a[4]+b[4]+5*a[0]*b[3],)


def table(cfg, widths):
    marks = cfg['base_marks']
    n = len(marks)
    # Even reflection at zero. At the outer boundary, extrapolate the cubic
    # through the final three centers and value zero at the boundary itself.
    x,y,z = marks[-1:-4:-1]
    a = [5*m for m in [marks[1],marks[0],*marks]]+[-15*x+5*y-z,-90*x+40*y-9*z]
    den = 5*cfg['mark_denominator']*6*(4*REF)**3
    total = 2*n*REF
    h = F(cfg['outer_radius'])/total
    edges = sorted({*(j*total//16 for j in range(17)),*(total-j*w for w in widths for j in range(1,6))})
    require(edges[0]==0, 'shell group boundary')
    i = 0
    table = {}
    current = (0,)*5
    for l in range(-1,n):
        lo = max(0,(2*l+1)*REF)
        end = min(total,(2*l+3)*REF)
        while lo<end:
            hi = min(end,edges[i+1])
            current = join(current,segment(a,l,lo,hi,REF))
            if hi==edges[i+1]:
                table[edges[i]] = current
                current = (0,)*5
                i += 1
            lo = hi
    require(i==len(edges)-1,'coverage')
    return h,den,total,table


def evaluate(data, width, R):
    h,den,n,parts = data
    groups = [(0,)*5 for _ in range(6)]
    for start, part in parts.items():
        j = 0
        # The group index is determined by the left endpoint of a half-open cell.
        if width:
            j = max(0,6-((n-start+width-1)//width))
        groups[j] = join(groups[j], part)
    return bounds(h,den,groups,R,width)


def bounds(h,den,groups,R,width):
    s,i,m,u,d = zip(*groups)
    S = [4*h**3*q/(3*den**3) for q in s]
    J = [4*h**3*q/(3*den**4) for q in i]
    I = sum(J)
    M = 4*h**3*sum(m)/(3*den**6)
    N = sum(R[j][l]*J[j]*S[l] for j in range(6) for l in range(6))
    D = sum(d)+5*sum(R[j][l]*u[j]*s[l] for j in range(6) for l in range(j))
    D *= 16*h**5/(30*den**6)
    p0,p1 = pi_range()
    A = 1-EPS+2*W
    cap = 1-EPS+2*W/p0**2
    require(0<W and 0<T and 0<A<1 and 0<cap<1 and 0<EPS<1,'caps')
    require(D>4*T*M and I>0 and N>0 and p1*D**3<8*I*N*N,'cube bounds')
    low = (1-EPS)*cube(p0*(D-4*T*M)**3/(I*N*N))+2*W/p1
    high = (1-EPS)*cube(p1*D**3/(I*N*N),True)+2*W/p0
    return dict(outer_group_cells=width, A=str(A), M_upper=decimal(cap,30,True),
                E_lower=decimal(low,27), E_upper=decimal(high,27,True),
                E_lower_exact=str(low), E_upper_exact=str(high))


def bulk_search(data, R):
    """All five contiguous zones on a 16-bin mesh, up to exact reflection.
    Maximize D^3/N^2 before heat, an upper bound for comparing this family
    with the achieved lower endpoint. All discarded common factors, including
    I, are positive and independent of the partition and permutation.
    """
    h, den, n, parts = data
    require(n%16==0,'bulk mesh')
    cells = [(0,)*5]*16
    for start, part in parts.items():
        j = 16*start//n
        cells[j] = join(cells[j],part)
    segments = {}
    for i in range(16):
        value = (0,)*5
        for j in range(i+1,17):
            value = join(value,cells[j-1])
            segments[i,j] = value
    edges = list(combinations(range(5),2))
    scale = lcm(*(q.denominator for row in R for q in row))
    patterns = []
    for perm in permutations(range(1,6)):
        if perm.index(2)>perm.index(5):
            continue  # reflection swaps 2<->5 and 3<->4
        patterns.append((perm,[int(scale*R[perm[a]][perm[b]]) for a,b in edges]))
    best_num,best_den,count = 0,1,0
    for cuts in combinations(range(1,16),4):
        groups = [segments[i,j] for i,j in zip((0,*cuts),(*cuts,16))]
        s,i,_,u,d = zip(*groups)
        D0 = sum(d)*scale
        N0 = sum(x*y for x,y in zip(s,i))*scale
        de = [5*u[b]*s[a] for a,b in edges]
        ne = [s[a]*i[b]+s[b]*i[a] for a,b in edges]
        for perm,weights in patterns:
            num = (D0+sum(x*y for x,y in zip(weights,de)))**3
            div = (N0+sum(x*y for x,y in zip(weights,ne)))**2
            count += 1
            if num*best_den>best_num*div:
                best_num,best_den = num,div
                arg = (cuts,perm,groups)
    cuts,perm,groups = arg
    order = (0,*perm)
    matrix = [[R[i][j] for j in order] for i in order]
    row = bounds(h,den,[(0,)*5,*groups],matrix,None)
    return dict(mesh=16, evaluated=count, cuts=cuts, permutation=perm,
                ordering='maximum before heat, upper for the entire 16-bin search',
                E_lower=row['E_lower'], E_upper=row['E_upper'])


def main():
    cfg = json.loads((Path(__file__).parent/SOURCE).read_text())
    R,gap = gram()
    widths = [2**j for j in (33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16)]
    data = table(cfg,widths)
    rows = [evaluate(data,w,R) for w in [0,*widths]]
    best = max(rows[1:], key=lambda r:F(r['E_lower_exact']))
    bulk = bulk_search(data,R)
    print('five zones',bulk)
    for r in rows:
        print(r['outer_group_cells'],r['E_lower'],r['E_upper'])
    report = dict(source=SOURCE, refinement=2*REF, shells=data[2], heat_time=str(T),
                  slack=str(EPS), poisson_weight=str(W), C5_gap=str(gap), points=POINTS,
                  rows=rows, best_nontrivial=best, five_zone_search=bulk)
    Path('.work/primal.json').write_text(json.dumps(report,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
