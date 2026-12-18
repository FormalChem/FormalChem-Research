"""A different branch with spatially varying contact and a small pair residual.

Assume N congruent cells of mass one related by a coordinate reflection
group, dm=rho dx. V_i(x)=int_i K(x,y) dm(y), M(x)=max_{j!=i} V_j(x)
on cell i, b=int_i M dm. For distinct cells let
    e_ij(x)=M(x)-V_j(x),   T_ij=e_ij(x)e_ji(y)/(int_i e_ij dm).
The denominators agree by symmetry. Use T=0 on diagonal blocks and
where denominator=0. Thus U=K+T>=K and int_j U(x,y) dm(y)=M(x) for
each j!=i. Set L=(V_i-M)/2>=0 by reflection, s=M-b/2, mu=s_+.

On L2(dm) let P subtract each cell mean. A=L Id-(U-s(x)-s(y))/2
annihilates all cell indicators. Test if
        integral (L+delta) |f|^2 dm >= <f,U f>/2 for P f=f.
If so A+P delta P is PSD. Its diagonal cost is int (L+delta) dm.
On each diagonal block the additional off-diagonal term is
-delta(x)-delta(y)+mean_i(delta), costing at most int_i delta dm in
the positive pair residual. All cross residuals are nonpositive. Hence
      J <= sum_i D[rho_i] + int s_- dm + 2 int delta dm.
By the unit-mass inequality the first term is at most C1 I, independent
of the shapes of the cells. This gives a sufficient condition with budget
(C_PS-C1) I for the two remaining terms. No smallness of the Coulomb
interactions between cells was assumed.
For arbitrary unit-mass cells raise each M by a cellwise constant so all
means equal b=max_i int_i M dm. Then the same argument applies even if
L is signed, provided L+delta is positive and the projected test holds.

The variable diagonal is realizable as a limit in the positive-part
functional: compress the whole PSD form on L2(dm) by finite conditional
expectations from refining partitions. Each compressed multiplication
kernel is nonnegative with double integral int (L+delta) dm. The remaining
kernel converges in L2(dm x dm) for these bounded compact profiles and
therefore in L1. Each compression is a PSD step kernel with c0=0. This
does not implement a constant-contact zero-residual operator. The required
projected spectral condition is checked numerically, not certified.
"""
import numpy as np
from spectral import PS, dot, top, weighted


def cost(mass, own, M, I, eps):
    L = (own-M)/2
    b = dot(mass,M)/mass.sum()
    delta = np.maximum(eps-L,0.)
    base = .5*dot(mass,own)/I
    price_loss = dot(mass,np.maximum(0., .5*b-M))/I
    floor_cost = dot(mass,delta)/I
    value = base+price_loss+2*floor_cost
    return np.sqrt(mass/(L+delta)), dict(
        floor=eps,own_energy_ratio=base,price_clip=price_loss,
        extra_contact=floor_cost,pair_upper=floor_cost,
        conditional_cost=value,minus_PS=value-PS,mean_M=b,
        min_L_on_support=L[mass>0].min())


def two_cells(A,K0,K1,g,h,eps=.016):
    mass = g*h
    total = K0(mass)
    diff = K1(mass)
    f, row = cost(mass,(total+diff)/2,(total-diff)/2,dot(h,h),eps)
    spec = {}
    err = {}
    for name,K,proj in [('even',K0,f),('odd',K1,f),('m1',A.coulomb(1),None)]:
        spec[name],err[name] = top(weighted(K,f),f,proj)
    row.update(spectrum=spec,condition_margin=1-max(spec.values()),
               max_spectral_residual=max(err.values()))
    return row
