"""Two-cell obstruction including the actual positive part. Integrate in dm.
This is NOT a lower bound for arbitrary Schur certificates or exchange.

Let h=(K+2 F_off)/2+diag(c) >= k=K/2 in form order. This covers M2
and contact-corrected Yukawa/Hermite blocks and positive mixtures.
Assume finite pairings on indicators, denoted h(E,G), h(E)=h(E,E).
For two unit cells C_i symmetry forces identical cross averages, so
M|i=2h(.,C_j), j!=i, b=2h(C_1,C_2), T=0. Set L=h(.,C_i)-M/2
(includes c), s=M-b/2, mu=s_+, P subtract each cell mean.
For ANY integrable delta (even signed) suppose d=L+delta >= 0 and
 A=diag(d)-h+sym(s tensor 1)+off(P delta P) >= 0.
sym averages both orientations. This is the additional PSD form after
screening (c cancels). These conditions follow from the projected test
with nonnegative extra diagonal d-c. The off kernel within each cell is
mean_i(delta)-delta(x)-delta(y), zero between cells. The exact cost is
 Y=int d + int mu + R
where R=sum_i R_i integrates [off(P delta P)-sym(s_- tensor 1)]_+
over C_i^2. This is also the compression limit for integrable kernels:
on shrinking diagonal blocks the L1 mass of the ordinary kernels goes to
zero and the compressed multiplication carries int d. For delta>=0 the
stated hybrid envelope replaces R by int delta >= R.

Let A0 be a core of mass m=1+e=151/150, B its exterior. Put D=k(A0),
assume sup K(.,A0)<=3D. Claim Y >= (1-51e^2)D. Assume Y<D, else done.
In cell i write A_i=C_i intersect A0, B_i=C_i intersect B, p=mass(A_i),
l=1-p. Use d_B, delta_A, S_B, n_A etc for the cell integrals of d,delta,
s,s_- over the indicated parts. The signed integrals of off(P delta P)
on A_i^2 and B_i^2 are respectively
 r_A=p^2 delta_B-p(2-p)delta_A, r_B=l^2 delta_A-(1-p^2)delta_B.
Put W_i=d_B+mu_B+n_A+R_i-r_A, W=sum W_i, S=int_A0 s.
R_i >= r_A-p n_A + R_B where R_B is the positive residual on B_i^2.
Thus W_i >= d_B+mu_B+R_B >= h(B_i), the last step by A on B_i.
Also sum h(C_i)<=Y by A on C_i (use R_i>=-int_i delta-int_i s_-).
As int_A0 mu=S+sum n_A, Y+e S-W=int_A0 d + m S + sum r_A.
Testing A on A0 therefore gives
 D <= h(A0) <= Y+e S-W,    S<=Y.
Put z=sqrt(D W). By Cauchy for h, sum_i |h(B_i,C_j)| <= z (j!=i).
Hence S=(2-m/2)b-2 sum_i h(B_i,C_j) <= (3/2)b_+ + 2z.

Choose i with smaller p=t, so e<=t<=151/300.
If t<=z/D expand b=2h(A_i,A_j)+2h(B_i,C_j)+2h(C_i,B_j)-2h(B_i,B_j).
2h(A_i,A_j) <= 2k(A_i,A_j)+(h-k)(A0) by h>=k.
With 2|h(B_i,B_j)|<=W this gives b<=3Dt+eD-W+2z+W<=5z+eD.
If t>z/D use 0<=h(B_i)<=d_B+r_B+l S_B. Eliminate delta_A
between this inequality and W_i>=d_B-r_A, then substitute
delta_B=d_B-h(B_i,C_i)+h(B_i,C_j) and S_B=2h(B_i,C_j)-bl/2:
 l^2 W_i >= (2l-1)d_B-2pl[h(B_i,C_i)+l h(B_i,C_j)]
             +(1-l^2)l^2 b/2.
Since d_B<=W_i and the bracket is <=sqrt(1+l^2) z by Cauchy,
 b <= 2 max(1,(p/l)^2) W/((1+l)t) + 4 sqrt(1+l^2) z/(l(1+l))
   <= (3/2) W/t + (13/2) z <= 8z.
For the second coefficient use sqrt(1+l^2)/l decreasing in l.
Hence S<=14z+3eD/2. Completing the square gives
 D<=Y+14e sqrt(DW)+3e^2D/2-W <= Y+(49+3/2)e^2D, proving the claim.

The example has two disjoint polynomial clouds, masses m,2-m,
radii 1,H, distance H+2. For p0(r)=a(1-r)_+^6/(4 pi), Newton integration
gives D and the moments below. No optimizer assumption is needed.
N=2 is minimal among integer cell counts by the unit-mass theorem.
The proof fixes M,T,s,mu=s_+. It does not constrain arbitrary alternative
prices or pair residuals, or an independent decomposition into subproblems.

Extension to every integer N>=3 for the quoted ENVELOPE (delta>=0).
Here use H=10000*N^2, halo mass N-m, otherwise the same example. Its
I^3 still has the upper bound used below since ((N-m)/m)^(4/3)/N^2<=1.
Let M>=2h(.,C_j) for every j!=i, with common integral b and arbitrary
nonnegative cross completion T with the prescribed marginals. A now
subtracts T/2 as well. In this paragraph Y=int d+int mu+int delta.
Set W_i=d_B+mu_B+delta_A+(1-p^2)delta_B+n_A. Testing on A0 and
dropping the nonnegative T gives D<=int_A0 d+m S+sum r_A
<=Y+e S-W, since r_A<=p^2 delta_B. On B_i use r_B to get
 0<=h(B_i)<=d_B+mu_B+delta_A-(1-p^2)delta_B-l n_B.
Thus sum h(B_i)<=W, sum h(C_i)<=Y, l n_B<=W_i, and
l(delta_B+n_B/2)<=W_i. Put z=sqrt(YW). The identity
 h(B_i,C_i)=d_B-delta_B+S_B/2+bl/4
multiplied by l and summed yields b sum l^2/4<=z+W by Cauchy.
As sum l^2>=(N-m)^2/N this bounds b_+. Next write
 S=sum l S_A + sum p S_A.
Use S_A=b/2-S_B<=b/2+n_B in the first sum. For the second sum choose
j!=i with h(C_j)<=Y/(N-1), giving
 S_A<=b(2-p)/2+2 sqrt(h(B_i)Y/(N-1)).
Hence S<=(N+m)b_+/2+W+2 sqrt(m/(N-1)) z<=8(z+W),
since 2N(N+m)/(N-m)^2<=6.1 and 2 sqrt(m/(N-1))<=1.5 for N>=3.
Complete the square to obtain D<=Y(1+16e^2/(1-8e)), so the weaker
(1-51e^2)D lower bound used below also holds. This extension alone
does not cover recalculating the actual positive part instead of the
envelope. The N=2 result above does cover that recalculation.
"""
from fractions import Fraction as Q
from math import comb, factorial
from variation import PI_HI, M2


def beta(i,j):
    return Q(factorial(i-1)*factorial(j-1),factorial(i+j-1))


def record():
    e = Q(1,150)
    m,H = 1+e,10000
    pi_lo = Q(M2['pi_lo'])
    a = 1/beta(3,7)
    D1 = a*a*sum((-1)**j*comb(6,j)*beta(5+j,7)/(3+j) for j in range(7))
    D = D1*m*m
    I1_cube_hi = a**4*beta(3,9)**3/(4*pi_lo)
    I_cube_hi = I1_cube_hi*m**4*(1+Q(1,H))**3
    Q_lo = m*m*a*a*beta(3,13)/(4*PI_HI)
    target_cube_hi = Q('1.174')**3*81/(32*pi_lo)
    lower = (1-51*e**2)*D
    l = 1-m/2
    margins = dict(
        potential=3*D-m*a*beta(2,7),
        coefficient_W=Q(3,2)-2*((1-l)/l)**2/(1+l),
        coefficient_z_squared=Q(13,2)**2-16*(1+l*l)/(l*(1+l))**2,
        cost_cube=lower**3-target_cube_hi*I_cube_hi,
        contrast=4*Q_lo/I_cube_hi-Q('1.1633'),
        unit_C1_cube=D1**3/I1_cube_hi-Q('1.09')**3)
    if min(margins.values())<=0:
        raise ArithmeticError(margins)
    return dict(classification='OBSTRUCTION',scope='Two unit cells, prescribed M,T,s,mu=s_+, arbitrary delta, exact positive part or quoted envelope, form-PSD screens',
                derivation='barrier.py',N=2,core_mass=str(m),halo_mass=str(2-m),
                radii=[1,H],distance=H+2,profile='a (1-r)_+^6 / (4 pi)',a=str(a),
                D1=str(D1),D_core=str(D),I_cube_upper=str(I_cube_hi),
                Y_lower=str(lower),Y_over_I_lower_approx=float(lower**3/I_cube_hi)**(1/3),
                contrast_lower_approx=float(4*Q_lo/I_cube_hi),
                PS_cube_upper=str(target_cube_hi),
                exact_strict_slacks={key:str(v) for key,v in margins.items()})
