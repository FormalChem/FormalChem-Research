"""Stage 8 Track 8B probe -- exact rational audit of the screening exponent.

Re-derives every exponent and constant asserted in STAGE8_DESIGN.md section 8B,
mirroring
  attempts/Conjectures/W4_IonizationSublinear/probes/stage7_universal_probe/screening.py
and the Lean body of probes/stage7_universal_probe/spec_screening.py.

Model (Hartree):  H = -Delta/2 - Z/r + 1/|x-y|,  N <= 2Z (Lieb),
  A = int n/r <= 4 Z^{4/3},   T <= (8/3)(11449/10000) Z N^{1/3}
  smearing    K = min_d [ N/(2d) + d A^2 ] = sqrt(2N) A = 8 Z^{11/6},  d=(1/4)Z^{-5/6}
  exterior    N-Z <= m(5u)-Z + 1 + 2 q(u) + 6Nd/u + 14 sqrt(uK) + sqrt(7N/u)
  far         q(2r)^2 <= 4rK + 17920 Z^{5/3}/r + q(r)^2/3
              =>  q(R)^2 <= (12/5) K R + 107520 Z^{5/3}/R
  near        (m(5a)-Z)^2 <= 10a K + (5/4)pi^2 N/(lam^2 a) + 10 lam Z^2
              with w = lam a, lam = Z^{-nu}, a <= (25/2) Z^{-rho}, a >= 1/(4 Z^{1/3})
Screening radius R = Z^{-rho}  (radius = (5/2) Z^{-rho}).
"""
from fractions import Fraction as F
from math import sqrt, pi
import json, pathlib

OUT = {}

# ---------------------------------------------------------------- 1. smearing optimum
# min_d N/(2d)+dA^2 at d=sqrt(N)/(A sqrt2), value sqrt(2N) A; N=2Z, A=4Z^{4/3}
def smearing_numeric(Z):
    N=2*Z; A=4*Z**(4/3)
    d=(N/(2*A*A))**0.5
    return d, N/(2*d)+d*A*A
for Z in [1e3,1e6,1e9]:
    d,val=smearing_numeric(Z)
    OUT.setdefault('smearing_numeric',[]).append(dict(
        Z=Z, d_over_Zm56=d/Z**(-5/6), K_over_Z116=val/Z**(11/6)))
OUT['smearing_exact']=dict(d='(1/4)Z^{-5/6}', K='8 Z^{11/6}',
    note='11/6 = 1/2 (electron number) + 4/3 (nuclear attraction A)')

# ---------------------------------------------------------------- 2. exponent functions
# a <= (25/2) Z^{-rho}  and  a >= 1/(4 Z^{1/3})  => 1/a <= 4 Z^{1/3}
def far_sq_exps(rho):    return [F(11,6)-rho, F(5,3)+rho]
def near_sq_exps(rho,nu): return [F(11,6)-rho, F(4,3)+2*nu, F(2)-nu]
FAR_C  = [F(48), F(107520)*F(2,5)]                    # 48, 43008
NEAR_C = [F(10)*F(25,2)*8, F(10)*F(355,36), F(10)]    # 1000, 10*pi^2 (pi=355/113), 10
def alpha(rho,nu):
    return max(far_sq_exps(rho)+near_sq_exps(rho,nu))/2

# --- current formalization: rho=1/18, nu=2/9
rho0,nu0=F(1,18),F(2,9)
OUT['current']=dict(rho=str(rho0), nu=str(nu0),
    far_exps=[str(e) for e in far_sq_exps(rho0)],
    near_exps=[str(e) for e in near_sq_exps(rho0,nu0)],
    alpha=str(alpha(rho0,nu0)), sq_budget='16/9', linear='8/9',
    consistent_with_lean=bool(alpha(rho0,nu0)==F(8,9)))

# --- exact analytic floor: near branch balances at nu=2/9 independently of rho
assert F(4,3)+2*F(2,9) == F(2)-F(2,9) == F(16,9)     # near lambda balance
assert F(11,6)-F(1,18) == F(16,9)                     # term1 catches up at rho=1/18
assert F(5,3)+F(1,12) == F(7,4)                       # far branch alone would allow 7/8
OUT['analytic_floor']=dict(
    near_balance_nu='2/9', near_floor_sq='16/9', near_floor_alpha='8/9',
    far_balance_rho='1/12', far_floor_alpha='7/8',
    overall_floor_alpha='8/9', argmin=dict(rho='1/18',nu='2/9'),
    note='near branch pins 16/9 independently of rho; 8/9 is the exact method floor')

# --- joint grid: confirm min over (rho,nu) is 8/9 at (1/18,2/9)
best=None
r=F(-1,6)
while r<=F(1,3):
    nu=F(0)
    while nu<=F(1,2):
        a=alpha(r,nu)
        if best is None or a<best[2]: best=(r,nu,a)
        nu+=F(1,72)
    r+=F(1,84)
OUT['grid_min']=dict(rho=str(best[0]),nu=str(best[1]),alpha=str(best[2]),
    equals_8_9=bool(best[2]==F(8,9)),
    equals_lean_choice=bool(best[0]==rho0 and best[1]==nu0))

# --- constants at rho=1/18, nu=2/9 (the Lean assembly, reproduced)
# far: q^2 <= 48 t^32 + 43008 t^31 ; t=Z^{1/18}>=13 => <= (48+43008/13) t^32 <= 58^2 t^32
lean_far = F(48)+F(43008,13)
OUT['lean_far_check']=dict(value=str(lean_far), budget=str(F(58)**2),
    ok=bool(lean_far<=F(58)**2))
# near: q^2 <= 1000 t^32 + 25/4 t^26/a + 20 t^32 with t^26/a<=4t^32
lean_near = F(1000)+F(25,4)*4+F(20)
OUT['lean_near_check']=dict(value=str(lean_near), budget=str(F(33)**2),
    ok=bool(lean_near<=F(33)**2))
# field: 14 sqrt(KR), R=(5/2)t^{-1}=2.5 Z^{-1/18}, K=8Z^{11/6} => KR=20 Z^{16/9}
OUT['field_check']=dict(KR_exponent=str(F(11,6)-F(1,18)),
    coeff_used='(5/2)*8=20 -> 14 sqrt(20) for far? 14^2*8*(5/2)=3920<=63^2',
    ok=bool(14**2*8*F(5,2)<=F(63)**2))
OUT['assembled']=dict(statement='N_c(Z) <= Z + 180 Z^(8/9)',
    near_total=33+140+1, far_total=2*58+63+1)

# ---------------------------------------------------------------- 3. TF-referenced family
tf={}
for delta in [F(0),F(1,7),F(1,6),F(1,3),F(1,2),F(2,3)]:
    sq=(F(7,3)-delta)+(-F(1,3)+delta/7)
    tf[str(delta)]=dict(sq_exponent=str(sq),alpha=str(sq/2))
OUT['tf_referenced']=tf
assert (F(7,3)-F(2,3))+(-F(1,3)+F(2,3)/7)==2*F(5,7)
OUT['tf_endpoint']=dict(delta='2/3',alpha='5/7',
    note='delta=2/3 reproduces Fefferman-Seco 5/7; delta->0 gives alpha->1 but constant -> infinity')

# ---------------------------------------------------------------- 4. no O(1) within the method
OUT['no_additive_O1']=dict(
    reason='q(R)^2 <= c1 Z^{11/6-rho}+c2 Z^{5/3+rho} and near lambda terms pin 16/9 independently of R',
    floor_alpha='8/9', floor_at=dict(rho='1/18',nu='2/9'),
    statement='every admissible R leaves additive exponent >= 8/9 > 0; 8/9 is attained and cannot be improved inside this method',
    to_reach_O1_requires='K = o(Z^2) at R~Z^{-1/3}: a many-body local configuration-energy bound below every known constant')

path=pathlib.Path(__file__).with_name('probe_8b_summary.json')
path.write_text(json.dumps(OUT,indent=1,default=str))
print(json.dumps({k:OUT[k] for k in ['current','analytic_floor','grid_min','lean_far_check','lean_near_check','field_check','tf_endpoint','no_additive_O1']},indent=1,default=str))
