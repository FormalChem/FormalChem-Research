"""Algebraic links between the trace and the machine-checked polynomials."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement
from math import comb, prod
from affine import EDGES, border, charts, expansion
from cycle_audit import cycles
from finite_prefix import border_terms, emission


def binary():
    """Taylor coefficients of the two-vertex continuous diagonal block."""
    for k in range(10):
        m=comb(k+3,3)
        a=Q(1,m)-Q(1,4)**k
        b=Q(comb(k+2,2),m)-Q(3,4)**k
        h=(Q(k+1,m)-Q(1,2)**k)/2
        if k<2:
            assert (a,b,h)==(0,0,0)
        else:
            assert a>0 and b>0 and a*b>h*h
    k=10
    assert comb(k+3,3)*Q(1,4)**k<=Q(1,4)
    assert comb(k+3,3)*Q(3,4)**k/comb(k+2,2)<=Q(1,4)
    assert comb(k+3,3)*Q(1,2)**k<=k+1
    # For each next k, the ratios of the three relative subtractions are
    # (k+4)/(4(k+1)), 3(k+4)/(4(k+3)), (k+4)/(2(k+2)), all <=1 at k>=10.
    assert Q(9,16)>Q(1,2)
    return True


def direct_weights(roots,n):
    @cache
    def weight(slot):
        h=[1]+[0]*n
        for i in slot:
            for j in range(1,n+1):h[j]+=roots[i]**4*h[j-1]
        return h[n]-comb(n+3,3)*prod(roots[i] for i in slot)**n
    return weight


def audit():
    if not __debug__:raise ArithmeticError('enabled assertions required')
    assert border()==border_terms()
    assert all(v==tuple((p,emission(p,pi)[m]) for p in sorted({p for p,s in border()}) if m in emission(p,pi))
               for (pi,m),v in charts().items())
    powers={p for p,s in border()}
    assert len(powers)==18 and all(sum(p)==5 and max(p)<=4 for p in powers)
    assert sum(abs(c) for c in border().values())==1026
    from affine import local, pole_data
    slots={s for _,ss in border() for s in ss}
    for s in slots:
        terms,d=local(s)
        assert sum(abs(c) for _,_,c,_ in terms)<=8 and sum(d)<=9 and all(0<=k<=3 for k in d)
        for (i,j,p,q),ds,_,degree in terms:
            assert 0<=j<=i<=4 and max(map(abs,(p,q)))<=12 and 0<=degree<=3
    # Numeric assignments are an independent transcription check in addition to
    # the divided-difference and bordered determinant identities.
    cases=0
    for n,x,y in ((1,2,3),(4,3,2),(18,2,2)):
        roots=(1,x,x*y);W=direct_weights(roots,n)
        gaps=(x**4-1,(x*y)**4-1,y**4-1)
        for slot in slots:
            total=Q(0)
            for (i,j,a,b),ds,c,d in pole_data(slot):
                total+=c*comb(n+3,d)*Q(x)**(i*n+a)*Q(y)**(j*n+b)/prod(z**e for z,e in zip(gaps,ds))
            assert total==W(slot)
        for step,row in ((1,charts()[(0,1,2),(4,1,0)]),(4,(((1,3,1),3),((2,2,1),2)))):
            co,den,removed=expansion(n,row,step)
            # Permit negative affine offsets in a symbolic Laurent polynomial.
            least_x=min(0,min(i*n+p for i,j,p,q in co))
            least_y=min(0,min(j*n+q for i,j,p,q in co))
            actual=Q(sum(c*x**(i*n+p-least_x)*y**(j*n+q-least_y) for (i,j,p,q),c in co.items()),
                     x**(-least_x)*y**(-least_y))
            gain=[Q((roots[j]**step-roots[i]**step)*roots[j]**(2*n),roots[j]**step) for i,j in EDGES]
            gaps=(x**4-1,(x*y)**4-1,y**4-1)
            encoded=dict(row)
            expected=sum(encoded.get(p,0)*c*prod(6*W(s) for s in ss)*
                         prod(z**(4-e-r) for z,e,r in zip(gain,p,removed))
                         for (p,ss),c in border().items() if p in encoded)*prod(z**r for z,r in zip(gaps,den))
            assert actual==expected
            cases+=1
    return dict(four_cycles=81,oriented_cycle_monomials=cycles(),border_terms=len(border()),
                distinct_raw_monomials=len(powers),boundary_raw=sum(0 in p for p in powers),
                chart_projections=len(charts()),distinct_projections=len(set(charts().values())),
                rational_kernel_crosschecks=cases,rational_slot_crosschecks=3*len(slots),binary_positive_definite=binary())


PROOF={
 'cycle_weight':[
    'For the coefficient normalized by the average of the words with n copies of A and four copies of B, mark one B and rotate inside the trace. This gives the uniform mean over the C_n=binom(n+3,3) weak compositions of n into four parts. For each oriented cycle with slots I the defect weight is W_I=h_n(a_I)/C_n-(prod_{i in I} r_i)^n, a_i=r_i^4.',
    'The uniform Dirichlet(1,1,1,1) integral of (sum S_i a_i)^n equals h_n(a_I)/C_n by the multinomial formula and the simplex monomial integral. Jensen and AM-GM give W_I>=0. Pure slots vanish.',
    'p_ij=|B_ij|^2, z_i=B_ii, tau=Re(B01 B12 B20), v_i=W_{i012}. The 81 cycles give defect/4=z^T M z+2 tau v^T z+c. M_ii=sum_j W_iiij p_ij, M_ij=W_iijj p_ij/2; c=sum_{i<j} W_iijj p_ij^2/2+sum_i v_i p_ij p_ik (j,k distinct from i).',
    'For positive edges and strict positive spectrum M is positive definite. Since tau^2<=p01*p02*p12, completing the square reduces the trace to P=c det M-(p01*p02*p12) v^T adj(M)v>=0. The 4x4 bordered matrix with blocks 2M, 2v, 2(p01*p02*p12)v^T, 2c has determinant 16P.'
 ],
 'binary_matrix':[
    'Translate the lower of the two n-scaled logits to zero and denote their gap by s. In the finite-continuum difference of the 2x2 edge block the Beta densities factor as 3[(1-u),u]^T[(1-u),u]. Its scalar multiplier (1-u+u exp(s/n))^n-exp(su) is nonnegative by AM-GM.',
    'With m=binom(k+3,3), the coefficients of s^k/k! in the continuum edge block are a=1/m-4^(-k), b=binom(k+2,2)/m-(3/4)^k, h=((k+1)/m-2^(-k))/2. For k=0,1 all vanish and for k=2,...,9 the checker verifies ab>h^2 and a,b>0.',
    'For k>=10 the two relative diagonal subtractions are <=1/4 and h>=0 as checked at 10 and by the decreasing successive ratios recorded in algebra.py. Then ab>=(9/16)binom(k+2,2)/m^2 and h^2<= (1/2)binom(k+2,2)/m^2. This proves strict positivity of the binary block for s>0.',
    'Each full M is a sum of edge matrices p_e L_e L_e^*. Cauchy-Binet expands det M using squared minors with nonnegative coefficients in p. Since c also has nonnegative coefficients, every coefficient of P whose exponent triple has a zero is nonnegative: the adjugate term is divisible by p01*p02*p12. The checker enumerates twelve such triples.'
 ],
 'finite_poles':[
    'In the positive strict interior normalize and order fourth roots as (1,x,xy) with x=exp(s), y=exp(t), s,t>0. Homogeneity of degree n in A justifies this scaling. For multiplicities m_i, h_n=[a_I] z^(n+3), as follows by taking [v^n] of prod(1-a_i v)^(-m_i) or by the residues of z^(n+3)/prod(z-a_i)^m_i.',
    'At pole i let r_j>=0 for j!=i, d=m_i-1-sum r_j>=0. Its contribution is binom(n+3,d) a_i^(n+3-d) prod_j (-1)^r_j binom(m_j+r_j-1,r_j)/(a_i-a_j)^(m_j+r_j). Subtract C_n times (prod r_i)^n. Multiplying each weight by 6 C_n makes every binomial factor polynomial integral in n. The numerator from a_2-a_1=x^4(y^4-1) uses the x^(-4k) offset.',
    'For a positive integral combination of raw edge monomials use the actual common denominators in (x^4-1,(xy)^4-1,y^4-1). For step h=1 or 4 set g_ij=(1-(r_i/r_j)^h)r_j^(2n). Substitute p_e=q_e/g_e and multiply by prod g_e^4. Remove common positive powers of the g_e before expanding. The formal exponents are (in+p,jn+q), i,j<=30, with polynomial amplitudes of degree at most 12.',
    'All Laurent exponent encodings are linear. Individual pole offsets have magnitude at most 12, each weight gains at most 36 in either offset from its local denominator expansion, and four weights together with the common denominators can be bounded more sharply: four bare pole offsets have magnitude <=48; the final total powers of the three common gaps are <=36, adding at most 144 in either variable; the seven gains add at most 28 more in absolute value. Thus final offsets lie strictly inside (-256,256), and the slope coordinates are in [0,30].',
    'At n=N+M the source polynomial coefficients have l1 norm bounded before extraction by 1026*max(row multiplier)*(6*8*max_{0<=d<=3} binom(N+4,d)*2^9)^4*2^43. Here a single slot has at most eight pole/balanced entries; the absolute sum of their integer multiplicity factors is bounded separately in the audit. Each local gap tuple has total degree <=9, the extra common gaps have degree <=36, and there are at most seven gains.'
 ],
 'newton':[
    'For rates lambda_0<...<lambda_{k-1}, set F_0=F and F_{j+1}=(d/ds-lambda_j)F_j. F_k=0. If all F_j(0)>=0, backward integration of (exp(-lambda_j s)F_j(s))\u0027=exp(-lambda_j s)F_{j+1}(s) proves F(s)>=0 on s>=0. Apply this first in t to the s-initial functions and then in s at every t.',
    'At fixed n equal rate pairs are combined and zeros removed. At n=N+M the checker verifies every adjacent intercept difference at N is positive and slopes are ordered. Every successive mixed initial polynomial is a sum of a source polynomial times affine differences in the two axes.',
    'Let H be the sum of the l1 norms of all source amplitude polynomials multiplied by (axis span at N+1)^(number of rates-1) on each axis. Each nonzero affine difference has l1 norm equal to its value at M=1. All signed coefficients after every operation are bounded by H. Evaluate at M=2^w>2H. A negative polynomial integer or a sign bit in any fixed-width digit rejects. With neither, every coefficient is nonnegative: at the least negative coefficient all lower digits have no borrow. GMP integer arithmetic recomputes the full arrays. Partial jet rectangles only provide local indices and cannot establish an entire row.'
 ],
 'closure':[
    'The positive interior result extends to repeated, zero and coincident eigenvalues of PSD A and zero edges of B by continuity in the fourth roots and matrix entries. Unitary diagonalization covers all complex Hermitian A>=0.',
    'At fixed real logits h take a_i=exp(h_i/n). For each slot the finite mean is E_S (sum S_i exp(h_i/n))^n, converging boundedly to E_S exp(sum S_i h_i) while the balanced term stays exp(sum h_i/4). Thus all finite orders imply C_4 for every pair of log gaps. If zero base eigenvalues are included in the multiplicative continuum convention, the same bounded convergence applies as positive eigenvalues decrease to zero.'
 ]
}
