module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7CellEnclosure.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian Set Universal
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1500000
namespace Li7.Interval
namespace Sample
variable (x y : Sample)
def expNeg : Sample :=
  let r := x / integer (2^144)
  let a := 1-r
  let b := 1/(1+r)
  ⟨Real.exp (-x.val),sqIter a.lo.toNat 0 144,sqIter b.hi.toNat 1 144,
    a.ok && b.ok,by
      simp only [Bool.and_eq_true]
      rintro ⟨ha,hb⟩
      have hs := scale_pos
      have h₁ : (a.lo.toNat:ℝ) ≤ scale*Real.exp (-r.val) := by
        have hl : a.val ≤ Real.exp (-r.val) := by
          simp only [a,val_sub,val_num,Nat.cast_one]
          linarith only [Real.add_one_le_exp (-r.val)]
        rw [← Int.cast_natCast,Int.toNat_eq_max]
        push_cast
        exact max_le ((a.bound ha).1.trans (mul_le_mul_of_nonneg_left hl hs.le)) (by positivity)
      have h₂ : (scale:ℝ)*Real.exp (-r.val) ≤ b.hi.toNat := by
        have hr : 0 < 1+r.val := by
          change ((1:Sample).ok && ((1:Sample)+r).recip.ok) = true at hb
          simp only [Bool.and_eq_true] at hb
          have hx := hb.2
          simp only [recip,Bool.and_eq_true,decide_eq_true_eq] at hx
          have h₀ : 0 < (((1:Sample)+r).lo:ℝ) := by exact_mod_cast hx.2
          have ht := pos_of_mul_pos_right (h₀.trans_le (((1:Sample)+r).bound hx.1).1) hs.le
          simpa only [val_add,val_num,Nat.cast_one] using ht
        have hh : Real.exp (-r.val) ≤ b.val := by
          simp only [b,val_div,val_add,val_num,Nat.cast_one,Real.exp_neg,one_div]
          exact inv_anti₀ hr (by linarith only [Real.add_one_le_exp r.val])
        exact (mul_le_mul_of_nonneg_left hh hs.le).trans
          ((b.bound hb).2.trans (by exact_mod_cast Int.self_le_toNat _))
      have ht := sqIter_bound (Real.exp_pos _).le h₁ h₂ 144
      rw [← Real.exp_nat_mul,show (((2:ℕ)^144:ℕ):ℝ)* -r.val = -x.val by
        simp only [r,val_div,val_integer,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
        field_simp] at ht
      push_cast
      exact ht⟩

@[simp] theorem val_expNeg : x.expNeg.val = Real.exp (-x.val) := rfl

/-- The logarithm hint is checked by enclosing its exponential and
bounding the discrepancy in both directions by log z ≤ z - 1. -/
def logRatio (hint : ℤ) : Sample :=
  let g := integer hint / integer (10^40)
  let z := x * g.expNeg
  let a := g + 1 - 1/z
  let b := g + z - 1
  ⟨Real.log x.val, a.lo, b.hi, a.ok && b.ok,by
    simp only [Bool.and_eq_true]
    rintro ⟨ha,hb⟩
    have h₁ : 0 < z.val := by
      change ((g+1).ok && (1/(z:Sample)).ok) = true at ha
      simp only [Bool.and_eq_true] at ha
      have ht := ha.2
      change ((1:Sample).ok && z.recip.ok) = true at ht
      simp only [recip,Bool.and_eq_true,decide_eq_true_eq] at ht
      exact pos_of_mul_pos_right ((show 0 < (z.lo:ℝ) by exact_mod_cast ht.2.2).trans_le
        (z.bound ht.2.1).1) scale_pos.le
    have hx : x.val ≠ 0 := left_ne_zero_of_mul h₁.ne'
    have he : Real.log z.val = Real.log x.val - g.val := by
      rw [show z.val = x.val * Real.exp (-g.val) from rfl,
        Real.log_mul hx (Real.exp_pos _).ne',Real.log_exp,sub_eq_add_neg]
    have hu := Real.log_le_sub_one_of_pos h₁
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h₁)
    rw [Real.log_inv] at hl
    refine ⟨(a.bound ha).1.trans (mul_le_mul_of_nonneg_left ?_ scale_pos.le),
      (mul_le_mul_of_nonneg_left ?_ scale_pos.le).trans (b.bound hb).2⟩
    · simp only [a,val_sub,val_add,val_div,val_num,Nat.cast_one,one_div]
      linarith only [he,hl]
    simp only [b,val_add,val_sub,val_num,Nat.cast_one]
    linarith only [he,hu]⟩

@[simp] theorem val_logRatio (hint : ℤ) : (x.logRatio hint).val = Real.log x.val := rfl

/-- Tail primitives of the three monomials needed for the cell integrals.
The exponential factor is shared among all orbits at a grid point. -/
def poly (k : ℕ) (a r : Sample) :=
  if k = 0 then 1/a else if k = 1 then (1+a*r)/a^2
  else (2 + 2*a*r + a^2*r^2)/a^3

def slater (k n : ℕ) (r : Sample) :=
  poly k (integer n / 2) r * (r/2).expNeg^n

def moment (k n : ℕ) (l r : Sample) := slater k n l - slater k n r

def primitive (k : ℕ) (a x : ℝ) :=
  (if k = 0 then 1/a else if k = 1 then (1+a*x)/a^2
    else (2 + 2*a*x + a^2*x^2)/a^3) * Real.exp (-a*x)

theorem val_slater (k n : ℕ) (r : Sample) :
    (slater k n r).val = primitive k (n/2) r.val := by
  simp only [slater,poly,primitive,val_mul,val_pow,val_expNeg,val_div,val_num,val_integer,
    val_add,apply_ite Sample.val,Int.cast_natCast, Nat.cast_one,Nat.cast_ofNat,← Real.exp_nat_mul]
  rw [show (n:ℝ) * -(r.val/2) = -(n/2 : ℝ)*r.val by ring]

private theorem primitive_diff {a : ℝ} (ha : 0 < a) (x : ℝ) {k : ℕ} (hk : k ≤ 2) :
    HasDerivAt (primitive k a) (-(x^k * Real.exp (-a*x))) x := by
  have h := hasDerivAt_id' x
  have he := (h.const_mul (-a)).exp
  interval_cases k
  · convert he.const_mul (1/a) using 1
    · rfl
    norm_num
    field_simp
  · convert (((h.const_mul a).const_add 1).div_const (a^2)).mul he using 1
    · rfl
    norm_num [Pi.pow_apply,Pi.add_apply]
    field_simp
    ring
  · convert ((((h.const_mul (2*a)).const_add 2).add
      ((h.pow 2).const_mul (a^2))).div_const (a^3)).mul he using 1
    · rfl
    norm_num [Pi.pow_apply,Pi.add_apply]
    field_simp
    ring

theorem moment_integral (k n : ℕ) (l r : Sample) (hk : k ≤ 2) (hn : 0 < n) :
    (moment k n l r).val =
      ∫ x in l.val..r.val, x^k * Real.exp (-(n:ℝ)/2*x) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := l.val) (b := r.val) (fun x _ => primitive_diff
      (by positivity : 0 < (n:ℝ)/2) x hk)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_neg] at h
  rw [moment,val_sub,val_slater,val_slater,neg_div]
  linarith only [h]

/-- The two grids agree at the join and both terminate at radius twenty. -/
def point (radial : Bool) (i : ℕ) : Sample :=
  let n := if radial then 112 else 40
  let m : ℕ := if radial then 40 else 14
  let j := integer (i-n : ℕ)
  if i < n then 6 * integer i ^ 2 / integer (n*n : ℕ)
  else 6 + 7*j*(j + integer m) / integer (m*m : ℕ)

theorem point_core {i : ℕ} (hi : i ≤ 112) : (point true i).val = LiMesh.grid i := by
  rcases hi.eq_or_lt with h|h
  · subst i;norm_num [point,LiMesh.grid]
  simp [point,h,LiMesh.grid]
  ring

theorem point_last : (point true 152).val = 20 ∧ (point false 54).val = 20 := by
  norm_num [point]

def sumTo (f : ℕ → Sample) : ℕ → Sample
  | 0 => 0
  | n+1 => sumTo f n + f n

theorem val_sumTo (f : ℕ → Sample) (n : ℕ) :
    (sumTo f n).val = ∑ i ∈ Finset.range n, (f i).val := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo,val_add,ih,Finset.sum_range_succ]

end Sample
end Li7.Interval
end
end AtomicIonization.Unconditional
