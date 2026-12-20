"""Replay the finite-charge witnesses and absorption constants in pure Lean Init."""
import json
from fractions import Fraction as F
from spec_kernel import Path, TemporaryDirectory, bench, save, HERE
from finite import root

HEADER = """
import Init
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Virial
abbrev Q := Rat
def k : Q := 189667/200000
def a : Q := 184147/80000
def b : Q := 89/60
def scale : Q := (7521/3200)*2*(11449/10000)
def c (ball : Bool) : Q :=
  let t : Q := if ball then 129/100 else 10/7
  (if ball then 9/10 else 3/4)/t - 1/(2*t^3)
def e (ball : Bool) : Q :=
  let t : Q := if ball then 129/100 else 10/7
  if ball then 1/2+1/(2*t^3) else 3/(4*t)
structure Row where
  z : Nat
  n : Nat
  l : Q
  r : Q
  lo : Q
  hi : Q
  floor : Q
def witness (ball : Bool) (w : Row) : Bool :=
  if w.n = 2*w.z+1 then true else
    let z : Q := w.z
    let n : Q := w.n
    let q := c ball*n-e ball*(if ball then w.hi else 1)
    let den := 2*w.l-z+q
    let v := z+scale*w.l^2/den/w.lo^2
    decide (9 ≤ w.n ∧ w.z < w.n ∧ w.n ≤ 2*w.z ∧ z ≤ 2*w.l ∧
       0 < w.r ∧ w.r ≤ 1/3 ∧ 0 < w.lo ∧ w.lo^3 ≤ n ∧ n ≤ w.hi^3 ∧
       0 < den ∧ 0 < w.floor ∧
       w.floor ≤ k*n-((1+a*w.r^2)*v+1/w.r+b*w.r))
def allCharges (ball : Bool) (rows : List Row) : Bool :=
  decide (rows.map Row.z = List.range' 1 118) && rows.all (witness ball)
def uniform (kin B u : Q) : Bool :=
  let d := kin*u
  let r : Q := 4809/8000
  let g : Q := 5/2
  decide (0 < k ∧ k < 1 ∧ 0 < r ∧ 3*r ≤ 2 ∧ 0 < kin ∧ 0 < u ∧ k^2 ≤ u^3 ∧
    4 ≤ B ∧ 2*k*B ≥ 3*g ∧ (k*B)^2 ≥ 3*g^2 + g^3/4 ∧
    d*(g-a*r^2) ≥ b*r*(1+g/4) ∧ d+a*r^2+1/r < k*B)
def improved (ball : Bool) (B u : Q) : Bool :=
  let l := 1-c ball/k
  decide (0 < e ball ∧ 1/2 ≤ l ∧ c ball > e ball/3 ∧
    c ball*B > e ball*(13/10) ∧ (13/10:Q)^3 ≥ 2) && uniform (scale*l) B u
"""
def run():
    original=json.loads((HERE/'summary.json').read_text())['C']
    u=root(F(189667,200000)**2)[1]
    code=HEADER+f"""
theorem fixed : uniform (448753/125000) (6285333/1000000) ({u}) = true ∧
    1/k < 105448/100000 ∧ 1/k > 1 ∧ (10000/9513:Q) > 105119/100000 := by decide +kernel
"""
    out={}
    for name,boolean in [('pair','false'),('ball','true')]:
        src=original['virial_'+name]
        rows=src['witnesses']
        lines=[]
        for w in rows:
            z,n=w['Z'],w['exclude']
            if w.get('method')=='Lieb':
                lines.append(f'⟨{z},{n},0,0,0,0,0⟩')
            else:
                lo,hi=root(n)
                lines.append(f"⟨{z},{n},{w['lambda_H']},{w['r']},{lo},{hi},{w['margin_floor']}⟩")
        B=src['uniform_limit']['B']
        out[name]=dict(checked=len(rows),Lieb=sum(w.get('method')=='Lieb' for w in rows),
                       examples=[rows[i-1] for i in [73,118]], B=B,
                       c=src['c'],e=src['e'],lambda_all_over_Z=src['lambda_all_over_Z'])
        code+=f'def {name}Rows : List Row := [\n'+',\n'.join(lines)+']\n'
        code+=f"""
theorem {name} : c {boolean} = {src['c']} ∧ e {boolean} = {src['e']} ∧
    1-c {boolean}/k = {src['lambda_all_over_Z']} ∧
    improved {boolean} ({B}) ({u}) = true ∧
    allCharges {boolean} {name}Rows = true := by decide +kernel
#print axioms {name}
"""
    code+="""
theorem targets :
  ((ballRows[72]?).map Row.n = some 98) ∧ ((ballRows[117]?).map Row.n = some 149) ∧
  (1084899/200000:Q) < 54245/10000 := by decide +kernel
#print axioms fixed
#print axioms targets
end Virial
"""
    with TemporaryDirectory(dir='/tmp') as d:
        out['kernel']=bench(Path(d),'Virial',code,pure=True)
    save('finite',out)

CHARGES="""
import W4Ionization.Unconditional.RealHPSMain
open W4Ionization.RealHamiltonian
noncomputable section
namespace ChargeSpec
set_option maxHeartbeats 2200000
abbrev c : ℝ := 997690/2146689
abbrev e : ℝ := 3146689/4293378
abbrev k : ℝ := 189667/200000
abbrev a : ℝ := 184147/80000
abbrev b : ℝ := 89/60
abbrev cost : ℝ := 7521/3200*2*(11449/10000)
def rhs (Z r x q : ℝ) :=
  (1+a*r^2)*(Z+cost*(Z/2)^2/q/x^2)+1/r+b*r

def BallInput (Z N : ℕ) : Prop :=
  let x := (N:ℝ)^((1:ℝ)/3)
  ∀ r : ℝ, 0 < r → r ≤ 1/3 → k*N ≤ rhs Z r x (c*N-e*x)

theorem since {Z N n : ℕ} (hl : n ≤ N) (input : BallInput Z N)
    {r u v : ℝ} (hr : 0 < r) (hr' : r ≤ 1/3) (hu : 0 < u)
    (hu' : u^3 ≤ n) (hv : 1 ≤ v) (hv' : (n:ℝ) ≤ v^3)
    (hq : 0 < c*n-e*v) (hm : rhs Z r u (c*n-e*v) < k*n) : False := by
  let x := (N:ℝ)^((1:ℝ)/3)
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hx' : x^3 = N := by
    unfold x
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]; norm_num
  have hl' : (n:ℝ) ≤ N := by exact_mod_cast hl
  have hux : u ≤ x := by
    apply (pow_le_pow_iff_left₀ hu.le hx (by decide : (3:ℕ) ≠ 0)).mp
    rw [hx']
    exact hu'.trans hl'
  have hc : 0 < c := by norm_num [c]
  have he : 0 < e := by norm_num [e]
  have hq' : c*n-e*v ≤ c*N-e*x := by
    rcases le_or_gt x v with h|h
    · exact sub_le_sub (mul_le_mul_of_nonneg_left hl' hc.le)
        (mul_le_mul_of_nonneg_left h he.le)
    have hf : 0 ≤ x^2+x*v+v^2-3 := by nlinarith
    have hg : 3*(x-v) ≤ N-(n:ℝ) := by
      linarith only [mul_nonneg (sub_nonneg.mpr h.le) hf,hx',hv']
    have hb := mul_le_mul_of_nonneg_left hg hc.le
    have hi := mul_le_mul_of_nonneg_right (show e ≤ 3*c by norm_num [e,c]) (sub_nonneg.mpr h.le)
    linarith only [hb,hi]
  have ha : 0 < a := by norm_num [a]
  have ht : 0 < cost := by norm_num [cost]
  have hbound : rhs Z r x (c*N-e*x) ≤ rhs Z r u (c*n-e*v) := by
    unfold rhs
    have hxx : 0 < x := hu.trans_le hux
    have hqx : 0 < c*N-e*x := hq.trans_le hq'
    gcongr
  exact hm.not_ge ((mul_le_mul_of_nonneg_left hl' (show 0 ≤ k by norm_num [k])).trans
    ((input r hr hr').trans hbound))

theorem charge73 {N : ℕ} (hl : 98 ≤ N) (input : BallInput 73 N) : False := by
  apply since hl input (r:=274/1991) (u:=1152609/250000) (v:=4610437/1000000)
  all_goals norm_num [rhs,c,e,a,b,k,cost]
theorem charge118 {N : ℕ} (hl : 149 ≤ N) (input : BallInput 118 N) : False := by
  apply since hl input (r:=217/1833) (u:=5301459/1000000) (v:=265073/50000)
  all_goals norm_num [rhs,c,e,a,b,k,cost]
#print axioms charge73
#print axioms charge118
end ChargeSpec
end
"""

if __name__=='__main__':
    run()
    with TemporaryDirectory(dir='/tmp') as d:
        row=bench(Path(d),'Charges',CHARGES,stdin=True)
    save('charges',row)
