module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7BandInertia
public import FormalChemResearch.UniversalIonization.Spectral.RealLi7HighArithmetic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000


abbrev Higher := Fin 54 → ℝ

namespace Li7.High

def tridiagonal : List (ℤ × ℤ) → (ℕ → ℝ) → ℝ
  | [],_ => 0
  | (a,q)::rs,x =>
    a*(x 0)^2 + 2*q*x 0*x 1 + tridiagonal rs (fun i => x (i+1))

/-- Exact completion of the square with the quotient actually computed
by the integer recurrence. -/
theorem lower_step (p q : ℤ) (hp : 0 < p) (u v : ℝ) :
    (↑((-(q*q))/p-4 : ℤ) : ℝ) * v^2 ≤ p*u^2 + 2*q*u*v := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have he := (abs_lt.mp (Band.division_error (-(q*q)) p hp)).2
  rw [Int.cast_neg,Int.cast_mul,neg_div] at he
  have hs : 0 ≤ p*u^2 + 2*q*u*v + (q:ℝ)*q/p*v^2 := by
    apply nonneg_of_mul_nonneg_right _ hp'
    field_simp
    nlinarith only [sq_nonneg ((p:ℝ)*u+q*v)]
  rw [Int.cast_sub,Int.cast_ofNat]
  linarith only [hs,mul_le_mul_of_nonneg_right he.le (sq_nonneg v),sq_nonneg v]

theorem tri_sound (rs : List (ℤ × ℤ)) (d : ℤ) (hc : tri d rs = true)
    (x : ℕ → ℝ) (he : x rs.length = 0) : 0 ≤ tridiagonal rs x + d * x 0 ^ 2 := by
  induction rs generalizing d x with
  | nil =>
    simp only [List.length_nil] at he
    simp [tridiagonal,he]
  | cons r rs ih =>
    obtain ⟨a,q⟩ := r
    simp only [tri,Bool.and_eq_true,decide_eq_true_eq,gt_iff_lt] at hc
    have hh := ih _ hc.2 (fun i => x (i+1)) he
    have hs := lower_step (a+d) q hc.1 (x 0) (x 1)
    rw [Int.cast_add] at hs
    rw [tridiagonal]
    linarith only [hh,hs]

def extend (x : Higher) (i : ℕ) : ℝ := if hi : i < 54 then x ⟨i,hi⟩ else 0

end Li7.High

def highForm (x : Higher) : ℝ :=
  Li7.High.tridiagonal Li7.High.rows (Li7.High.extend x) / 10^20

theorem li_high_inertia (x : Higher) : 0 ≤ highForm x := by
  have h := Li7.nonradial_positive
  simp only [Li7.angCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have hc := Li7.High.tri_sound _ _ h.2 (Li7.High.extend x)
    (by rw [h.1];simp [Li7.High.extend])
  simp only [Int.cast_zero,zero_mul,add_zero] at hc
  exact div_nonneg hc (by norm_num)

theorem li_inertia :
    (∀ x : Nodes, ∃ l t : ℝ, ∀ m : ℝ, 0 ≤ meshForm x l t m) ∧
    ∀ y : Higher, 0 ≤ highForm y :=
  ⟨li_band_inertia,li_high_inertia⟩

end
end AtomicIonization.Unconditional
