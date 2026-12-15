"""Exact scalar implication, with two explicit external premises.

Input data: Shelley, Yang, Tartakovsky, Sharp Ionization Bounds for Helium
and Lithium, https://hexagonmath.org/pdf/2611.00325v1 pp. 13-16 and 70.
We use the C.14 *intervals* as hypotheses. No S134/P41 or C.14 integral
execution is certified by this file. We require H(2,3)>=C in addition.
Stage 6 currently has H(2,2)>=-2.903738, which would suffice together
with a separate no-binding theorem for He-. H(2,2) alone does not suffice.

Simpler form completion. In one spin component split by simultaneous
coordinate reflections on all electrons. Each parity sector contains
at most one hydrogenic n=2 source p. Higher shells may be degenerate.
For q=H-z and residual r=q u let v=<p,r>, b=<p,u>, e=<u,r>.
On p-perp q >= sum g_n P_n (n>=3, group the tail at the cutoff),
q >= -K P_2 + sum g_n P_n on the whole sector. Use the first n in
each degenerate shell as the full shell projection, not a scalar,
until the norm of the shell projection of r is identified. Since r
is a rotation scalar or a Cartesian vector, only the specified one
source per n contributes there, by spherical orthogonality. If the
cutoff is 4, only n=3 needs this identification. Cubic permutations
and reflections already suffice through n=3 (no invariant trace-free
quadratic, odd quadratic cannot transform as a vector).
For x write y=x-alpha*u. Then
 q[x] >= -K |<p,x>-alpha*b|^2 + 2 Re conj(alpha) v <p,x>
         - |alpha|^2 (e+R), R=sum_{n>=3} ||P_n r||^2/g_n.
Set alpha=K/(K*b+v) <p,x>. RHS is nonnegative when
 2*b*v + v^2/K - e - R >= 0.
No inverse of an unbounded operator, no eigenvector or simplicity
hypothesis. The estimate is homogeneous in the normalization of u.
"""
from fractions import Fraction as F

# Exact decimal interval endpoints in units of 10^-12.
# Order: A,D,N, then alternating B_n,V_n from n=2.
DATA={
    'S': [
        (633872331183, 633872821461),
        (100526504813, 107640835047),
        (25861096622130, 25861096625746),
        (4369279500354, 4369279500364),
        (162740889161, 162740939941),
        (-2519811045442, -2519811045409),
        (35012429476, 35012489149),
        (-351885973731, -351885973646),
        (-18396812622, -18396752955),
        (-194319038379, -194319038203),
        (-9880462815, -9880405542),
        (-129253886225, -129253885908),
        (-6454330094, -6454274838),
    ],
    'P': [
        (1058162598846, 1058162654330),
        (381799258126, 383836614894),
        (8460567526663, 8460567530500),
        (2498720734985, 2498720734986),
        (467043822051, 467043822207),
        (-1451977551312, -1451977551218),
        (74296072339, 74296072543),
    ],
}

def intervals(sector):
    return [(F(a,10**12),F(b,10**12)) for a,b in DATA[sector]]

def check(sector,z,C,cut):
    (A,a),(D,d),(N,n),*mv=intervals(sector)
    delta=z+F(15,2)
    assert 0<=delta and 4<=cut<=2+len(mv)//2
    g=lambda j: C*F(8,5)-F(8,3)-F(4,3*j*j)-z
    K=-g(2)
    assert K>0 and g(3)>0
    v=[(x-delta*B,y-delta*b) for (b,B),(x,y) in zip(mv[::2],mv[1::2])]
    b=mv[0][0]; v2=v[0][0]
    assert b>0 and v2>0
    ehi=a-delta*N
    qhi=d-2*delta*A+delta**2*n
    R=(qhi-v2**2)/g(cut)
    for j,(x,y) in enumerate(v[1:cut-2],3):
        R+=(1/g(j)-1/g(cut))*max(x*x,y*y)
    margin=2*b*v2+v2*v2/K-ehi-R
    return dict(z=z,C=C,first_omitted_n=cut,sector=sector,K=K,g3=g(3),g_tail=g(cut),
                b_lower=b,v_lower=v2,e_upper=ehi,residual_squared_upper=qhi,
                complement_cost_upper=R,completion_slack=margin,passes=margin>0)

def best(cut_s,C):
    lo,hi=-7497020,-7478000
    while hi-lo>1:
        mid=(lo+hi)//2
        if all(check(s,F(mid,10**6),C,c)['passes'] for s,c in [('S',cut_s),('P',4)]):
            lo=mid
        else:hi=mid
    pair=[check(s,F(lo,10**6),C,c) for s,c in [('S',cut_s),('P',4)]]
    assert all(x['passes'] for x in pair)
    return dict(bound=F(lo,10**6),margin_mHa=F(lo+7497020,1000),components=pair)

def run():
    C=-F(1451869,500000)
    results=[best(c,C) for c in range(4,8)]
    # Endpoint robustness with a weaker He- input.
    stress=[]
    for cutoff in range(4,8):
        z=-F(7497,1000)
        candidates=[-F(i,10000) for i in range(29038,29260)]
        passed=[x for x in candidates if all(check(s,z,x,c)['passes']
                for s,c in [('S',cutoff),('P',4)])]
        stress.append(dict(z=z,first_omitted_n=cutoff,weakest_grid_C=min(passed)))
    temple=[]
    for s in DATA:
        (a,A),(d,D),(n,N),*_=intervals(s)
        temple.append(dict(sector=s,energy=[a/N-F(15,2),A/n-F(15,2)],
                           variance=[d/N-(A/n)**2,D/n-(a/N)**2]))
    return dict(status='conditional',source='https://hexagonmath.org/pdf/2611.00325v1#page=70',
                external_inputs=['H(2,3) >= C','physical integrals of C.14'],
                charge=F(8,3),split=F(5,8),grid=results,stress=stress,
                moments_imply=temple,comparison_floor=C*F(8,5)-3,
                orthogonal_floor=C*F(8,5)-F(8,3)-F(4,27))

if __name__=='__main__':
    r=run()
    for rec in r['grid']:
        print(float(rec['bound']),[float(v['completion_slack']) for v in rec['components']])
    print([float(v['weakest_grid_C']) for v in r['stress']])
