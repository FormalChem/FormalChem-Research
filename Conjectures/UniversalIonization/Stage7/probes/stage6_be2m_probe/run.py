"""Rebuild all probe data in memory. No solver status or floating energy enters a bound."""
import os,sys,json
from pathlib import Path
from fractions import Fraction as F
from gmpy2 import mpq as Q
from importlib.metadata import version
from time import monotonic
import core,exterior,diagnostics,weighted,powers,schur

HERE=Path(__file__).resolve().parent
def num(q):
    return dict(rational=str(q),decimal=float(q))

def transfer(data,U):
    D=F(data['D1c']['DQG']['rigorous_lower'])
    wit=schur.run(U,[(0,1,6,7,8,9)],240)
    A,B,n,C,s=[F(v) for v in wit['moments'].values()]
    assert A>U and s==B*B/(C-U*n)>D-U>F(1,4)
    rows=[]
    for z in [U,D-F(1,4),F('-14.66'),F('-14.66736')]:
        lower=B*B/(C-z*n)
        rows.append(dict(z=str(z),schur_lower=num(lower),uniform_budget=num(D-z),
            uniform_margin_at_most=num(D-z-lower),margin_vs_quarter_at_most=num(F(1,4)-lower),
            directional_ratio_lower=num(lower/(A-z))))
    return dict(status='NO-GO for uniform Schur subtraction at U, state-dependent transfer unresolved',
                D=num(D),finite_margin=num(D-U),witness=wit,rows=rows,
                QHP_norm_squared_lower=num(B*B/n),QHQ_infimum_upper=num(C/n),
                inherited_R12_margin=num(F(data['D1c']['transfer']['R12']['combined_lower'])-U),
                inherited_increment=0,whole_space_loss_at_least=num(D-U),
                logic='If QHQ-z is not strictly positive, the positive-gap Schur test already fails. Otherwise S(z) >= |<q,Hp>|^2/<q,(H-z)q> in direction p. All witness moments are divided by ||p||^2. Uniform subtraction D-||S|| loses too much even with the exact inverse. This bound is a lower bound on a correction, not a bound on the true B12 ground-state error. In full space E6<=E5<=U independently implies D-E6>=D-U.')

def main():
    start=monotonic()
    data=json.loads((HERE.parent/'stage5_be2m_and_2p_probe/results.json').read_text())['D1']
    U=F(data['threshold_upper']['rational'])
    assert U==F('-14.6301238199')
    pair=core.pair_core(8)
    gap=core.ionization(F(pair['lower']),U)
    print('E2',float(F(pair['lower'])),'E3-E4',float(gap['gap']),flush=True)
    quad=weighted.certify(Q('.19'),Q('.149'),Q(str(U)),sub=256)
    power=powers.certify(Q('.08'),Q('.13'),Q(str(U)),Q('.045'),sub=320)
    assert F(power['weighted_residual'])>0 and F(quad['weighted_residual'])>0
    d=-F(power['margin_vs_E5'])
    fixed=exterior.fixed(data,pair,gap['gap'],d)
    for row in fixed:
        row['margin_Ha']=float(row['margin'])
        row['improvement']=row['margin']-row['stage5']
        row['closed']=row['margin']>0
        print('fixed',row['k'],float(row['margin']),flush=True)
    adaptive=exterior.adaptive(pair,U,d)
    ideal=diagnostics.ideal(U,gap['gap'])
    trans=transfer(data,U)
    esc=diagnostics.escape()
    methods=dict(
      assumptions='Nonrelativistic clamped point nucleus, spin 1/2 fermions, Hartrees. E_j=E(4,j), E6<=E5<=E4<=U by escape. Use the Stage 5 D1 rational CI U and its indicated exterior comparisons as inputs. Intervals and rational comparisons here are arithmetic certificates subject to the stated form arguments, not Lean theorems. All lower margins are against E5 unless marked otherwise. A uniform strictly positive full-space margin would contradict escape. The desired assertion is absence of binding.',
      pair='core.py uses s=r1+r2, t=r1-r2, u=r12, wave exp(-a s) P(s,t,u). D=u(s^2-t^2). The Stage 5 helium D H image gets the extra -8su P for Z=4. Integrate norm and mean rationally on |t|<=u<=s. Integrate the residual squared divided by D with Arb bounds for log(2) and pi^2. The fermion second level is >=-10 by the noninteracting spectrum. Temple gives mean-variance_upper/(-10-mean). With the old k2 cross penalty min(c s,cap), use second floor -10-cap and sd<=sd0+c sd(s), by Lipschitz contraction. E2 is below the trial mean, only the Temple lower enters the lower comparisons.',
      addition='For 3 electrons supported in B_b add an exterior spin orbital u=(r-b) exp(-alpha(r-b)) with uniform angles, zero inside. Disjoint support removes exchange and gives norm one after normalization and antisymmetrization. Shell averaging gives 3/r exactly for the three repulsions. Thus E3(B_b)>=E4+g_add, where g_add=<1/r>-alpha^2/2 or any lower bound thereof. With y=2 alpha(r-b), moments (j+2)!/2, lower-bound <1/r> by <P(y)>^2/<rP(y)^2>. No spherical hypothesis on the core.',
      inner_IMS='On three coordinates independently use (cos theta,sin theta). From radius a advance theta in 1024 equal steps, each of width dtheta/sqrt(2(eps+c sin^2 theta_left)), then extend constantly. The verified total width is <b-a. The Lipschitz form identity charges at most 3 eps plus c per exterior label. For m>=1 exterior labels use E_(3-m)+m(Barta4-c)-3 eps-U. The all-inner branch gives g_add-3 eps. This proves the stated E3-E4 gap without assuming a Be+ eigenvalue.',
      exterior_Barta='For r>R use positive radial u=(r-R) exp(-lambda(r-R)) in measure dr. Lower per particle is -lambda^2/2-(sqrt(q)-sqrt(lambda))_+^2/R. Use the same field before ordering the outer radii. For the jth smallest of m outer particles (j starts at 0), 1/d >=1/(2r_j) for each earlier one, and each of k core radii <=b supplies >=R/(R+b)/r_j. Clamp q=4-kR/(R+b)-j/2 below at zero. No derivatives of the ordering are needed. For a single particle in inner_IMS lambda=4 t^2 with rational t.',
      fixed='Keep Stage 5 smooth ramp on [6,12], per-coordinate cost I=(355/113)^2/200. k=0,1 inherited. k=2 retains its exact exterior and cross penalty with the new Temple state. For k=3,4,5 combine the inherited screened exterior floor including its IMS with E_k-E5 >= gap,0,0 respectively and subtract k I. k=6 uses the fully antisymmetric whole-space relative bound and subtracts 6 I. Mixed fixed labels do not permit removal against E5 across the label groups.',
      ideal='For the fictitious exact Z_eff=1 exterior, reuse radial.count on 3 particles, retaining 1/(r+s)>=a/((r+a)(s+a)), tangent at sum a/(r+a)=t. The continuum tail starts at 512 and t>=1/2. For k4 even exact neutral monopole screening leaves a negative IMS trial. Take u=sin(theta)+epsilon*(1-|r-7|)_+ up to 12, then a linear fall from 1 to 0 over length L. The base contribution on [6,12] vanishes by reflection. The cross term is -epsilon integral theta_second cos(theta) tent. On [6.5,7] tent>=1/2, cos>=9/10, and theta_prime rises from pi/20 to pi/10. Elsewhere on the tent theta_second>=0. Tent kinetic cost <=epsilon^2. Send the other electron to infinity with disjoint support. This upper witness concerns the separated exterior form only. For k5 ideal charge -1, 1/r pays the shell IMS, the exterior bottom remains zero.',
      adaptive='Separate construction from fixed labels. M=max r_i, a4=fourth smallest radius. First split at M in [M0,M1] with the same mollified ramp scaled to plateau length M1-M0-1. Compact branch pays I_max. Exterior branch next splits at t=clip(h(a4-L)/M,0,1), angle pi t^2/2. Far branch a4>=L admits the independent smooth [R,L] product split with k<=3, all paying 6 I_RL. For k=3 localize the three designated inner particles again by inner_IMS, with the parameters under inner_cut. For j remaining inside b, bound the three original outer particles by exterior_Barta(R,b,j,3), dropping their interactions with the 3-j new exterior particles. The positive far floor precedes the t split cost.',
      near='Near branch a4<=rho M. Keep permutation symmetry before removal. Partition with f_i=(r_i-a4)_+^3 divided by the Euclidean norm of f. Only the largest two radii M,s can occur, with x=(s-a4)/(M-a4). The normalized multipliers are symmetric in the remaining five labels, so each permits the E5 comparison. The other large electron contributes >=1/(2M). Four smaller radii give deficit <=4 a4/r_i^2. After averaging, at most 4 rho (1+x^4)/(M(1+x^6)) <= 9 rho/(2M) since 8y^2-9y^3<=2048/2187 for y=x^2. Normalization only decreases the squared gradient numerator. IMS cost <=18/(M-a4)^2. Ties have measure zero and all cutoffs are Lipschitz on this support.',
      recombination='Near lower D/M and far lower B combine to D/M+(B-D/M) sin^2(angle). The angle cost is <=A sin(angle)/M^2 since |grad t|^2 <=(h^2+1)/M^2 and sin(pi t^2/2)>=t^2. Completing the square yields [D-A^2/(4 M0^3(B-D/M0))]/M. The first M cutoff costs at most M1 I_max/M on its transition. This gives a positive quadratic form on the exterior branch, with no uniform positive gap as M tends to infinity. The remaining compact problem includes the first cutoff cost. Ordered-radius labels here are not the original fixed IMS sectors.',
      weighted_identity='Set p=2 or 3/2, f_i=r_i^(p/2), F=sqrt(beta+sum f_i^2), L=H6-E5+d. F L F = beta L + sum f_i L f_i + (|grad F|^2-sum |grad f_i|^2)/2. Start on antisymmetric smooth functions away from singularities and extend by the form core, using F>=sqrt(beta). Remove H5>=E5 in each f_i term. Bound -beta E5>=-beta U. Radial integration in u=r psi gives coefficient (1+r^p/beta)/2 on |u_prime|^2 and centrifugal ell(ell+1)(1/r^2+r^(p-2)/beta)/2 after dividing by beta. The remaining potential is -4/r + W_Laplace + [(gamma-4)r^(p-1)+d r^p-p(p-1)r^(p-2)/4]/beta plus the gradient correction. Subtract the Laplace constant once. The stored residual is beta times the Pauli sum minus beta times (constant+U-d), accounting for gradient corrections. Positive residual proves E6>=E5-d. It does not prove E6>=U-d.',
      gradient='For p=2, |grad F|^2=sum r_i^2/(beta+sum r_i^2) >= sum r_i^2/(beta+6r_i^2) by concavity. For p=3/2 use |grad F|^2/2 >= lambda*(3/4)sum sqrt(r_i)-3 lambda^2 F^2 by a square on the six radial components. Replace d by d-3 lambda^2 including the constant and gamma by gamma+3 lambda/4.',
      spherical='Let v=2 sqrt(rs)/(r+s), w=(1+cos)/2. Pair ratio (r^p+s^p)/[distance*(r^(p-1)+s^(p-1))] equals (1-v^2/2)/sqrt(1-v^2 w) at p=2 and (1-v/2)/sqrt(1-v^2 w) at p=3/2. Integer Bernstein proves a Legendre minorant with nonnegative coefficients, argument v^2 at p=2 and v at p=3/2. Each nonconstant mode gives a PSD matrix after multiplication by r^(p-1)+s^(p-1). For p=2, (r+s)v^(2k) is a separable product times (r+s)^(-(2k-1)). For p=3/2 use (sqrt(r)+sqrt(s))/(r+s)=(1+v)/(sqrt(r)+sqrt(s)), then multiply by separable factors and (r+s)^(-(k-1)). Cauchy kernels, v, P1, P2 are PSD. Dropping squares costs their diagonals, hence gamma=5 c00-sum_nonconstant c.',
      laplace='Reuse Stage 5 bound.choose with boost zero, m,u supplied in millionths and W rounded down at 10^14. On t in [a,b] Jensen uses x=(a^2+ab+b^2)/3, g=exp(-x r^2). Tangent to exp(2x xi.xj) at -u and completion of (sum g-m)^2 give W[(1+u)m g-((1+u)/2+xr^2)g^2] per electron and subtract W(1+u)m^2/2. Nodes are 4(j/M)^2. No kinetic cost.',
      sturm='Use Stage 5 curvature lower cells, nuclear chord and centrifugal tangent. Variable kinetic coefficient uses its left endpoint. For p=2 subtract d h^2/(4 beta) from the quadratic chord and use left Jensen endpoint. For p=3/2 take tangents of -G sqrt(r), D r^(3/2) and positive inverse square root, chord for negative inverse square root. Directed rational square root endpoints. First interval uses |u(r)|^2<=r int|u_prime|^2. On later cells split affine and zero-end bubble, pay epsilon sup|V| on affine mass and use pi^2>9 on bubble. Integer outward LDL counts negatives with Neumann split at 16. Tail uses monotonic power terms and y exp(-2y)<=1/5. Rows are ell,index,floor,negative_count. Pauli multiplicities 2 for each s and 6 for first p, last s and first p also bound omitted levels.',
      escape='At d=0 keep two electrons in fixed compact packets. Put four in disjoint smooth balls of radius sqrt(R) at tetrahedral vertices of radius R. Antisymmetrize, keeping the two core radii below any positive pinning thresholds. Weighted kinetic and fixed-beta costs are o(R^(p-1)). The coefficient is 3 sqrt(6)-8<0. Thus the reduced weighted form after dropping the H5 remainder has infimum minus infinity for any fixed p in [3/2,3] with only two bounded-core moment penalties. This also obstructs a purely angular Barta bound on the full fibre. It does not exclude a third radius constraint or using the H5 remainder. Other listed shell coefficients are witnesses only.',
      schur='schur.py uses radial t^n(1-t)^q at t=r/12, normalized angular measure, real s and sqrt(3) omega_j. Same first five shells and Gram-Schmidt order as Stage 5. Remaining shells are orthogonalized separately in each angular channel. Spin orbital 2i+s uses spatial labels[i]. Beta moments and triangle integration are exact. Determinant coefficients refer to unnormalized orthogonal orbitals. All q determinants contain at least one orbital outside P. Rounded coefficients are reevaluated by exact Slater-Condon sums.')
    result=dict(probe='Stage 6 Wave 0 Probe-6C1',Z=4,N=6,status='PARTIAL',strict_positive_target='NO-GO',
         best_relative_lower=num(-d),binding_energy_interval_Ha=['0',str(d)],proof_scope='Exact arithmetic research probe. Continuum reductions are mathematical arguments, Lean not run. No proof of Nc(4)<=5.',target='E(4,6)-E(4,5) >= 0',threshold_upper=num(U),
         route1=dict(status='PARTIAL',fixed_radii=[6,12],fixed_margin_reference='E(4,5) after IMS',adaptive_scope='Only the far branch uses k=0..3 product labels. The symmetric near branch covers at most two large radii jointly. No fixed-label k=4 or k=5 closure is inferred.',pair=pair,Be_plus_relative=gap,fixed_R6_R12=fixed,ideal_monopoles=ideal,adaptive=adaptive),
         route2=dict(status='PARTIAL',quadratic=quad,power_three_halves=power,zero_deficit_obstruction=esc),
         route3=trans,derivations=methods,
         not_run=['Lean','direct absolute three- or four-electron Temple certificate','state-dependent full Schur upper bound','global optimization over weights or cutoffs'],
         reproducibility=dict(command='CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 taskset -c 68-71 python3 -B run.py',
             arithmetic_replay='With the same environment and interpreter, run -B replay.py for both radial inertia ledgers and the independent Stage 5 Slater-Condon reconstruction. Core and IMS inequalities are computed by run.py.',input='../stage5_be2m_and_2p_probe/results.json D1',python='python3',cores=sorted(os.sched_getaffinity(0)),
             packages={name:version(name) for name in ['gmpy2','python-flint','numpy','scipy']},seconds=monotonic()-start))
    (HERE/'results.json').write_text(json.dumps(result,indent=2,default=str,allow_nan=False)+'\n')
    print('PARTIAL',float(-d),'Schur',trans['rows'][0]['schur_lower']['decimal'],'elapsed',monotonic()-start,flush=True)
if __name__=='__main__':
    main()
