"""Inner projection of the positive pair remainder on all 45 active spin pairs.

Zero-extend the ball into R^3. Use EXACT free hydrogenic n=1,2 projectors:
h >= -8 P_1 - 2 P_2 -(8/9)(1-P_1-P_2). This form lower bound survives
Dirichlet restriction without making the restricted orbitals orthonormal.
For 0<=b<1/(2R) and active wedge inclusion A, weighted Cauchy gives
  v-b >= A [A* 1_box (v-b)^(-1) A]^(-1) A*
as a quadratic form on box-supported functions (expectations by extension).
Majorize its inverse Gram by diagonal D to obtain v>=b+A D^(-1) A*.
d/(1-b*d) <= r_i+r_j+2*b/(1-2Rb)*(r_i^2+r_j^2) on the box, d=r_ij.
Positive separable RHS can be integrated on full space. Majorize its
one-body compression by t_c on the 1s and t_v on the 2s,2p shell.

At fixed active particle number k, X=n_core has spectrum 0,1,2.
The expectation weights for X=2,0,1 are P_cc, Q_cc, G_{12,12}+G_{21,21}.
With fixed k any shell-diagonal pair energy is an affine combination of
these three nonnegative numbers summing to one. This is an explicit PQG
dual. Slater determinants attain each admissible value; T1,T2 leave it
unchanged. The k=0,1 sectors use vacuum and exact one-body positivity.
The infinite flat tail has enough distinct orbitals to realize all counts
in the FULL comparison operator. Restricting its trial determinants to the
physical box is unnecessary when deriving a lower bound on the latter.
"""
import json
from fractions import Fraction as F
from math import comb
from pathlib import Path

ROOT=Path(__file__).resolve().parent
REF=F('-14.667356')


def moments(q,delta):
    # Compression of r+q*r^2. 1s-2s matrix elements:
    # r12=-64/(81 sqrt(2) Z), r2_12=-1024/(243 sqrt(2) Z^2).
    # Diagonal (1s,2s,2p) of r: (3/2,6,5)/Z; of r^2: (3,42,30)/Z^2.
    z=4
    off2=(F(64,81*z)+q*F(1024,243*z*z))**2/2
    tc=F(3,2*z)+q*F(3,z*z)+delta
    tv=max(F(5,z)+q*F(30,z*z), F(6,z)+q*F(42,z*z)+off2/delta)
    return tc,tv


def dual(n,r,b,delta):
    q=2*b/(1-2*r*b)
    tc,tv=moments(q,delta)
    wcc,wcv,wvv=1/(2*tc),1/(tc+tv),1/(2*tv)
    sectors=[]
    for k in range(n+1):
        row={}
        for c in range(min(k,2)+1):
            v=k-c
            e=-8*c-2*v-F(8,9)*(n-k)+b*comb(n,2)
            e+=wcc*comb(c,2)+wcv*c*v+wvv*comb(v,2)
            row[c]=e
        sectors.append(row)
    return min(min(row.values()) for row in sectors),sectors,(wcc,wcv,wvv)


def main():
    rows=[]
    for r in (12,16,20,25):
        for n in (4,5,6):
            best=None
            # Grid chooses rational parameters only. Their optimality is not needed.
            for i in range(31):
                b=F(i,64*r)
                for j in range(1,61):
                    delta=F(j,200)
                    val,_,_=dual(n,r,b,delta)
                    if best is None or val>best[0]:
                        best=(val,b,delta)
            val,b,d=best
            _,sectors,weights=dual(n,r,b,d)
            rows.append(dict(R=r,N=n,pair_floor=str(b),majorant_delta=str(d),
                       pair_inner_projection_rank=45,active_spin_orbitals=10,
                       pair_weights_cc_cv_vv=list(map(str,weights)),
                       by_active_count_and_core_occupation=[{c:str(v) for c,v in x.items()} for x in sectors],
                       energy_PQG_equals_PQGT1_equals_PQGT1T2=str(val),lower_Ha=float(val),
                       minus_reference=str(val-REF),
                       parameter_independent_model_ceiling=str(-16-F(8,9)*(n-2)+F(4,3)+F(comb(n,2),2*r)),
                       ceiling_witness="2 core, N-2 tail; tc>=3/8 implies wcc<=4/3; b<1/(2R). This upper bound is only for the infimum of the intermediate operators constructed here.",
                       minimizers=[[k,c] for k,x in enumerate(sectors)
                                                              for c,v in x.items() if v==val]))
    src=ROOT.parent/'newtool_feshbach_be2m'
    ims=json.loads((src/'pair_ims.json').read_text())['ims']
    result=dict(domain="(B_R)^N with one-particle Dirichlet walls; comparison minimized on the extended full Hilbert space",
           source_method="https://doi.org/10.1103/PhysRev.139.A357",
           pair_projection="45-dimensional weighted inner projection of v-b onto all spin pairs of the complete n=1,2 shells, followed by a diagonal inverse-Gram lower estimate; nonzero even for core-valence pairs",
           tail="one-body floor -8/9. Active-tail and tail-tail pairs receive only b.",
           certificate="At each fixed active count k, the scalar energy minus its minimum is the nonnegative weighted sum of the P_cc, Q_cc, and two G exchange diagonals detailed in the script. Determinant upper witnesses in the comparison model satisfy T1/T2. Sector decomposition is justified for this intermediate Hamiltonian only.",
           rows=rows,
           ims_reference="prior pair_ims.json uses its own rational neutral trial upper, including IMS cost, k is inside count",
           existing_IMS_at_25=[{key:x[key] for key in ('k','sector_lower','threshold_trial','ims_cost_upper')}
                               for x in ims if x['R2']==25])
    (ROOT/'lifting.json').write_text(json.dumps(result,indent=2)+'\n')
    print([(x['R'],x['lower_Ha'],x['minimizers']) for x in rows if x['N']==6])


if __name__=='__main__':
    main()
