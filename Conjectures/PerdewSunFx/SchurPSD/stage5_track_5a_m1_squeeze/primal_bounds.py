"""Full-spectrum audit. See also the derivation in Stage 4 primal.py.

For every positive shell label a_i and unit v_i in the checked Gram, set
lambda^3 = I/(pi N), b_i=lambda a_i, f_i=G_t*(b_i^3 1_i),
c=(1-eps)/(pi lambda^4 I). Put c R_ij b_i/b_j^3 (f_i*f_j)(u/b_i)
at theta=b_j/b_i for each unordered b_i>=b_j (half for i=j).
Add w/(pi^2 (1+u^2)^2) at theta=1. The nonnegative Gram entries
R_ij<=1 and sum_j f_j/b_j^3 <= 1 (heat-smoothed ball) give, for all r,
M(r) <= c sum_i b_i int f_i + 2w/pi^2. This includes r=0.

In dnu=k^2 dk/(2 pi^2), set
T_omega psi(q) = sum_i v_i b_i^(-1+i omega) fhat_i(q) psi(q/b_i).
By q=b_i k, expanding the square gives the forward dilation with
theta^(2+i omega) phat_ij(k) and its adjoint. Thus, on the WHOLE k axis,
<psi,K_omega psi> = c ||T_omega psi||^2 + 2w int exp(-k)|psi|^2 dnu.
Finite sums, bounded dilations and heat decay also place the constant
function 1 in the form domain by cutoff. Its square is
d = 2 sum theta^2 cos(omega log theta) p_theta(0) <= M(0) <= 1.
Hence the joint form is K_omega[psi+v0]+(1-d)|v0|^2. It controls the
cross terms between low and high k as well as the contact for every
Mellin phase. In unitary log-k coordinates the factor on shift -log b_i
is v_i sqrt(b_i) b_i^(i omega) fhat_i(q). Freezing at q=0 gives a
nonnegative symbol plus 2w at every log frequency. For the high tail
the same factorization applies without freezing and without a uniform gap.
"""
from fractions import Fraction as F
import importlib.util
import json
from pathlib import Path
import sys

from flint import arb, ctx
import numpy as np
from certify_laguerre import PROBE, STAGE4, cube_sign, decimal, pi_interval, require, strict

STORED = Path('primal_audit.json')
REF, WIDTH = 2**34,2**18
EPS,T,W = F('1e-34'),F('1e-39'),F('1e-36')


def A(x):
    return arb(str(F(x)))


def profile():
    # Numerical proposal only. The rounded integers are stored and the
    # proof below does not depend on solving the Lane-Emden equation.
    from scipy.integrate import solve_ivp
    from scipy.optimize import brentq
    a = 1.e-5
    sol = solve_ivp(lambda x,q:[q[1],-2*q[1]/x-q[0]**3],(a,7.),[1-a*a/6,-a/3],
                    method='DOP853',dense_output=True,max_step=.005,rtol=1e-13,atol=1e-15)
    require(sol.success,'profile proposal')
    end = brentq(lambda x:sol.sol(x)[0],6.8,7.,xtol=1.e-15)
    n = 8192
    marks = np.rint(1.e16*sol.sol((np.arange(n)+.5)*end/n)[0]).astype(np.int64).tolist()
    return dict(base_marks=marks,mark_denominator=10**16,outer_radius='1')


def shell_proof(cfg):
    # Use the frozen exact polynomial sums, at a finer resolution, without
    # changing any input file. The Stage 4 segment proof checks positivity
    # and monotonicity; summation of degree <=22 uses forward differences.
    spec = importlib.util.spec_from_file_location('shell4',STAGE4.parent/'primal.py')
    shell = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shell)
    shell.REF = REF
    marks = cfg['base_marks']
    require(len(marks)==8192 and all(type(x) is int and x>0 for x in marks)
            and cfg['mark_denominator']==10**16 and cfg['outer_radius']=='1','profile dimensions')
    R,gap = shell.gram()
    h,den,n,parts = shell.table(cfg,[WIDTH])
    require(n==2*REF*len(marks) and 0<5*WIDTH<n and gap>0,'shell count')
    groups = [(0,)*5 for _ in range(6)]
    for start,part in sorted(parts.items()):
        j = max(0,6-((n-start+WIDTH-1)//WIDTH))
        groups[j] = shell.join(groups[j],part)
    s,i,m,u,d = zip(*groups)
    S = [4*h**3*q/(3*den**3) for q in s]
    J = [4*h**3*q/(3*den**4) for q in i]
    I = sum(J)
    M = 4*h**3*sum(m)/(3*den**6)
    N = sum(R[j][l]*J[j]*S[l] for j in range(6) for l in range(6))
    D = (sum(d)+5*sum(R[j][l]*u[j]*s[l] for j in range(6) for l in range(j)))*16*h**5/(30*den**6)
    # D omits pi^2. The Fourier heat loss is bounded via
    # 1-exp(-2 t q^2) <= 2 t q^2, hence <=4*pi*t*||rho||_2^2.
    require(min(I,N,M,T,W)>0 and D>4*T*M and 2*W<EPS<1,'physical parameters')
    p0,p1 = pi_interval()
    mass,cap = 1-EPS+2*W,1-EPS+2*W/p0**2
    require(mass<1 and cap<1,'uniform marginal')
    with ctx.workprec(192):
        pi = arb.pi()
        marginal = 1-A(EPS)+2*A(W)/pi**2
        lam3 = A(I)/(pi*A(N))
        c = (1-A(EPS))/(pi*lam3.root(3)**4*A(I))
        require(marginal<1 and lam3>0 and c>0,'all radii and positive scaling')
        require(c*pi**2*lam3.root(3)**7*A(N)+2*A(W)<1,'A')
        lo = (1-A(EPS))*(pi*A(D-4*T*M)**3/A(I*N*N)).root(3)+2*A(W)/pi
        hi = (1-A(EPS))*(pi*A(D)**3/A(I*N*N)).root(3)+2*A(W)/pi
        unit = 10**36
        low = F(int((lo*unit).lower().floor().unique_fmpz()),unit)
        high = F(int((hi*unit).upper().ceil().unique_fmpz()),unit)
        require(A(low)<lo and hi<A(high),'outward rounding')
        # Independent integer comparisons with Machin's rational endpoints.
        require(0 < ((low-2*W/p1)/(1-EPS))**3 < p0*(D-4*T*M)**3/(I*N*N)
                and ((high-2*W/p0)/(1-EPS))**3 > p1*D**3/(I*N*N),'energy rational crosscheck')
        balls = dict(marginal=marginal.str(44),energy_lower=lo.str(44),energy_upper=hi.str(44),
                     prefactor=c.str(44),lambda_cubed=lam3.str(44))
    return dict(E_lower_exact=str(low),E_upper_exact=str(high),E_lower=decimal(low,36),
                E_upper=decimal(high,36,True),cube_test_sign=cube_sign(low),full_spectrum=True,
                shell_count=n,refinement=2*REF,outer_group_cells=WIDTH,heat_time=str(T),
                poisson_weight=str(W),slack=str(EPS),gram_points=shell.POINTS,A=str(mass),
                M_all_r_upper_exact=str(cap),arb_bits=192,enclosures=balls,
                K='c T_omega* T_omega + 2w exp(-k)',low_k='K >= 2w exp(-K0) on 0 <= k <= K0',
                high_k='K >= 2w exp(-k) on k >= K0, no uniform gap',
                all_k_with_contact='K_omega[psi+v0]+(1-d)|v0|^2; d<=M(0)<1',
                source='stage4_track_4b1_m1_infimum/primal.py: gram, segment, table, join')


def compact_rejections(sdp):
    # On a compact log-k interval J the off-diagonal kernel is bounded
    # by 4/(3h) sum_{j>0} x_j, using |shell_ft|<=1 and spline<=2/3.
    # The unit-normalized indicator of J therefore pays at most that
    # bound times |J|. Include the full multiplier on the entire interval.
    z = np.load(PROBE/'coarse.npz')
    J,R,D = z['J'],z['R'],z['D']
    diag = np.where(J==0)[0]
    require(J[-1]==0 and R[-1]<0 and D[-1]>0 and min(R[:-1])>=0
            and np.all(D>0),'shell dictionary')
    result = []
    with ctx.workprec(192):
        k = np.arange(1,150000)*.001
        ids = diag[:-1]
        mat = np.exp(-.5*(k[:,None]*D[ids])**2)*np.sinc(k[:,None]*R[ids]/np.pi)
        for x in sdp['candidates']:
            v = np.array(x)
            require(len(v)==len(J) and min(v)>=0,'nonnegative weights')
            center = F(1+int(np.argmin(mat@v[ids]+v[-1]*(1+(k/D[-1])**2)**-2)),1000)
            width = F('1e-12')
            b = A(center).union(A(center+width))
            diag_val = A(x[-1])/(1+(b/A(D[-1]))**2)**2
            for j in ids:
                q = b*A(R[j])
                sinc = q.sin()/q if R[j] else arb(1)
                diag_val += A(x[j])*sinc*(-(b*A(D[j]))**2/2).exp()
            off = 4*sum(A(x[j]) for j in np.where(J>0)[0])/(3*A(float(z['h'])))
            upper = 2*diag_val+off*A(width/center)
            require(upper<0 and upper.is_finite(),'Rayleigh rejection')
            result.append(dict(k_left=str(center),k_width=str(width),omega=0,
                               log_indicator_rayleigh_upper=upper.str(15)))
    require(len(result)==len(sdp['runs'])==4,'search history')
    return result


def main(generate):
    if generate:
        cfg,sdp = profile(),strict('.work/sdp.log')
    else:
        previous = strict(STORED)
        cfg,sdp = previous['profile'],previous['numerical_search']
    proof = shell_proof(cfg)
    bad = compact_rejections(sdp)
    gain = F(proof['E_lower_exact'])-F(strict(STAGE4)['lower_exact'])
    obj = dict(full_spectrum=proof,profile=cfg,numerical_search=sdp,
               compact_arb_rejections=bad,stage4_gain_exact=str(gain),improved=gain>0)
    if generate:
        STORED.write_text(json.dumps(obj,allow_nan=False,separators=(',',':'))+'\n')
    require(strict(STORED)==json.loads(json.dumps(obj,allow_nan=False)),'primal replay mismatch')
    print('primal PASS',proof['E_lower'],'SDP compact rejections',len(bad),'improved',gain>0,flush=True)
    return proof


if __name__=='__main__':
    main(sys.argv[1]=='generate')
