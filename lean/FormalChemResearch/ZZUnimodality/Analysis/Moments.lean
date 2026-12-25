module

public import FormalChemResearch.ZZUnimodality.Darroch
public import FormalChemResearch.ZZUnimodality.Gap
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace FormalChemResearch.ZZ
open Polynomial

theorem coeff_shift (p : ℕ[X]) (k : ℕ) :
    (p.comp (X+1)).coeff k = ∑ j ∈ p.support, p.coeff j * j.choose k := by
  simp only [comp_eq_sum_left,Polynomial.sum,finsetSum_coeff,coeff_C_mul,coeff_X_add_one_pow,Nat.cast_id]

end FormalChemResearch.ZZ
namespace FormalChemResearch.ZZ.Tilt
open Polynomial Set
noncomputable section
/-- Apply the Euler operator once and twice to obtain the unnormalized raw moments. -/
def partition (t : ℝ) : ℕ[X] →+* ℝ := eval₂RingHom (Nat.castRingHom ℝ) t
def first (t : ℝ) (P : ℕ[X]) := t * partition t (derivative P)
def rawSecond (t : ℝ) (P : ℕ[X]) := first t P + t^2 * partition t (derivative (derivative P))
def expectation (t : ℝ) (P : ℕ[X]) := first t P / partition t P
def dispersion (t : ℝ) (P : ℕ[X]) := rawSecond t P / partition t P - (expectation t P)^2
def margin (t A : ℝ) (P : ℕ[X]) := A * expectation t P - dispersion t P

private theorem first_mul (t : ℝ) (P Q : ℕ[X]) :
    first t (P*Q) = first t P * partition t Q + partition t P * first t Q := by
  simp [first, derivative_mul]; ring
private theorem second_mul (t : ℝ) (P Q : ℕ[X]) :
    rawSecond t (P*Q) = rawSecond t P * partition t Q + 2*first t P*first t Q + partition t P*rawSecond t Q := by
  simp [rawSecond, first, derivative_mul]; ring

theorem mean_mul {t : ℝ} {P Q : ℕ[X]} (hp : partition t P ≠ 0) (hq : partition t Q ≠ 0) :
    expectation t (P*Q) = expectation t P + expectation t Q := by
  rw [expectation, first_mul, map_mul]; unfold expectation; field_simp

theorem variance_mul {t : ℝ} {P Q : ℕ[X]} (hp : partition t P ≠ 0) (hq : partition t Q ≠ 0) :
    dispersion t (P*Q) = dispersion t P + dispersion t Q := by
  simp only [dispersion, second_mul, map_mul, expectation, first_mul]; field_simp; ring

def inBand (t A : ℝ) : Prop :=
  (1 ≤ t ∧ t ≤ 9/5 ∧ A = 18/25) ∨ (9/5 ≤ t ∧ t ≤ 2 ∧ A = 3/5) ∨
  (2 ≤ t ∧ t ≤ 43/20 ∧ A = 13/25) ∨ (43/20 ≤ t ∧ t ≤ 23/10 ∧ A = 23/50) ∨
  (23/10 ≤ t ∧ t ≤ 49/20 ∧ A = 12/25) ∨ (49/20 ≤ t ∧ t ≤ 13/5 ∧ A = 7/16) ∨
  (13/5 ≤ t ∧ t ≤ 10/3 ∧ A = 3/7)

theorem band_bounds {t A : ℝ} (ha : inBand t A) : 0 < t ∧ t ≤ 10/3 := by
  rcases ha with a|a|a|a|a|a|a <;> constructor <;> linarith [a.1,a.2.1]
private theorem Z_deriv (P : ℕ[X]) (t : ℝ) :
    HasDerivAt (fun x => partition x P) (partition t P.derivative) t := by
  simpa only [partition,coe_eval₂RingHom,derivative_map,eval_map] using
    (P.map (Nat.castRingHom ℝ)).hasDerivAt t

theorem mean_deriv (P : ℕ[X]) {t : ℝ} (ht : 0 < t) (hz : partition t P ≠ 0) :
    HasDerivAt (fun x => expectation x P) (dispersion t P/t) t := by
  apply (((hasDerivAt_id t).mul (Z_deriv P.derivative t)).div (Z_deriv P t) hz).congr_deriv
  dsimp; unfold dispersion rawSecond expectation first; field_simp

theorem band_covers {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 10/3) : ∃ A, inBand t A ∧ A ≤ 1 := by
  unfold inBand
  by_cases h₁ : t ≤ 9/5
  · exact ⟨18/25,Or.inl ⟨lo,h₁,rfl⟩,by norm_num⟩
  by_cases h₂ : t ≤ 2
  · exact ⟨3/5,Or.inr (.inl ⟨by linarith,h₂,rfl⟩),by norm_num⟩
  by_cases h₃ : t ≤ 43/20
  · exact ⟨13/25,Or.inr (.inr (.inl ⟨by linarith,h₃,rfl⟩)),by norm_num⟩
  by_cases h₄ : t ≤ 23/10
  · exact ⟨23/50,Or.inr (.inr (.inr (.inl ⟨by linarith,h₄,rfl⟩))),by norm_num⟩
  by_cases h₅ : t ≤ 49/20
  · exact ⟨12/25,Or.inr (.inr (.inr (.inr (.inl ⟨by linarith,h₅,rfl⟩)))),by norm_num⟩
  by_cases h₆ : t ≤ 13/5
  · exact ⟨7/16,Or.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith,h₆,rfl⟩))))),by norm_num⟩
  exact ⟨3/7,Or.inr (.inr (.inr (.inr (.inr (.inr ⟨by linarith,hi,rfl⟩))))),by norm_num⟩

def thinning (P : ℕ[X]) (s : ℝ) (k : ℕ) : ℝ :=
  let t := 1+s
  let q := s/t
  ∑ j ∈ P.support, (P.coeff j : ℝ)*t^j/partition t P *
    (j.choose k : ℝ)*q^k*(1-q)^(j-k)

theorem thinning_identity (P : ℕ[X]) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    thinning P s k = ((P.comp (X+1)).coeff k : ℝ)*s^k/partition (1+s) P := by
  unfold thinning
  rw [FormalChemResearch.ZZ.coeff_shift]
  push_cast
  rw [Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : k ≤ j
  · let t := 1+s
    have tp : 0 < t := by dsimp [t]; linarith
    have eq : 1-s/t=1/t := by field_simp; dsimp [t]; ring
    have pow : t^j=t^k*t^(j-k) := by rw [← pow_add,Nat.add_sub_of_le hj]
    change (P.coeff j : ℝ)*t^j/partition t P*(j.choose k : ℝ)*(s/t)^k*(1-s/t)^(j-k) = _
    rw [eq,pow,div_pow,one_div,inv_pow]
    by_cases zp : partition t P=0
    · change _ = _ / partition t P; simp [zp]
    · change _ = _ / partition t P; field_simp
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]


end
end FormalChemResearch.ZZ.Tilt
namespace FormalChemResearch.ZZ.Analysis
open Polynomial FormalChemResearch.ZZ.Tilt

def tiltedMass (P : ℕ[X]) (t : ℝ) (i : ℕ) : ℝ := P.coeff i * t^i

theorem partition_sum (P : ℕ[X]) (t : ℝ) :
    partition t P = ∑ i ∈ P.support, tiltedMass P t i := by
  simp [partition, eval₂_eq_sum, sum_def, tiltedMass]

theorem first_sum (P : ℕ[X]) (t : ℝ) :
    first t P = ∑ i ∈ P.support, tiltedMass P t i * i := by
  unfold first
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [derivative_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases i with
  | zero => simp [tiltedMass]
  | succ n => simp only [C_mul_X_pow_eq_monomial, derivative_monomial]; simp [partition, tiltedMass, pow_succ]; ring

theorem second_sum (P : ℕ[X]) (t : ℝ) :
    rawSecond t P = ∑ i ∈ P.support, tiltedMass P t i * (i:ℝ)^2 := by
  rw [rawSecond, first_sum]
  conv_lhs => enter [2,2]; rw [P.as_sum_support_C_mul_X_pow]
  rw [derivative_sum, derivative_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases i with _ | (_ | n)
  · simp [tiltedMass]
  · simp [tiltedMass, partition, derivative_mul]
  · simp only [C_mul_X_pow_eq_monomial, derivative_monomial]; simp [tiltedMass, partition, pow_succ]; ring

theorem partition_pos_of_ne_zero {P : ℕ[X]} (h : P ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < partition t P := by
  rw [partition_sum]
  apply Finset.sum_pos
  · intro i hi
    exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (mem_support_iff.mp hi)) (pow_pos ht _)
  · exact support_nonempty.mpr h

theorem centered_sum (P : ℕ[X]) (t : ℝ) (hp : partition t P ≠ 0) :
    ∑ i ∈ P.support, tiltedMass P t i * ((i:ℝ)-expectation t P)^2 = partition t P * dispersion t P := by
  calc
    _ = ∑ i ∈ P.support, (tiltedMass P t i*i^2 - tiltedMass P t i*i*(2*expectation t P)
          + tiltedMass P t i*(expectation t P)^2) := by
      apply Finset.sum_congr rfl; intro i _; ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← partition_sum, ← first_sum, ← second_sum]
      unfold dispersion expectation
      field_simp
      ring

end FormalChemResearch.ZZ.Analysis

namespace FormalChemResearch.ZZ.Analysis
open Polynomial FormalChemResearch.ZZ.Tilt Set

private theorem covariance (s : Finset ℕ) (a f : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hf : Monotone f) :
    (∑ i ∈ s, a i*i) * (∑ j ∈ s, a j*f j) ≤
      (∑ i ∈ s, a i) * ∑ j ∈ s, a j*j*f j := by
  let g (i j : ℕ) := a i*a j*((i:ℝ)-j)*(f i-f j)
  have nonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, g i j := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    unfold g; rw [mul_assoc]
    apply mul_nonneg (mul_nonneg (ha _) (ha _))
    rcases le_total i j with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)) (sub_nonpos.mpr (hf h))
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (sub_nonneg.mpr (hf h))
  have eq : ∑ i ∈ s, ∑ j ∈ s, g i j =
      2*((∑ i ∈ s, a i)*(∑ j ∈ s, a j*j*f j) -
        (∑ i ∈ s, a i*i)*(∑ j ∈ s, a j*f j)) := by
    have symm : (∑ i ∈ s, a i*i*f i)*(∑ j ∈ s, a j) = (∑ i ∈ s, a i)*(∑ j ∈ s, a j*j*f j) := mul_comm ..
    have symm' : (∑ i ∈ s, a i*f i)*(∑ j ∈ s, a j*j) = (∑ i ∈ s, a i*i)*(∑ j ∈ s, a j*f j) := mul_comm ..
    calc
      _ = (∑ i ∈ s, a i*i*f i)*(∑ j ∈ s, a j) - (∑ i ∈ s, a i*i)*(∑ j ∈ s, a j*f j) -
          (∑ i ∈ s, a i*f i)*(∑ j ∈ s, a j*j) + (∑ i ∈ s, a i)*(∑ j ∈ s, a j*j*f j) := by
        simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
        unfold g; ring
      _ = _ := by rw [symm,symm']; ring
  linarith

theorem shifted_mean_prefix_bound (P : ℕ[X]) (k : ℕ) :
    let b := (P.comp (X+1)).coeff
    (expectation 1 P-k)*(b k : ℝ) ≤ (k+1 : ℝ)*b (k+1) := by
  dsimp only
  by_cases hP : P = 0
  · simp [hP]
  let a (i : ℕ) : ℝ := P.coeff i
  let f (i : ℕ) : ℝ := i.choose k
  have cov := covariance P.support a f (fun _ => by dsimp [a]; positivity)
    (fun _ _ h => by dsimp [f]; exact_mod_cast Nat.choose_le_choose k h)
  have zpos := partition_pos_of_ne_zero hP (by norm_num : 0 < (1:ℝ))
  have z : partition 1 P = ∑ i ∈ P.support, a i := by simp [partition_sum,tiltedMass,a]
  have num : first 1 P = ∑ i ∈ P.support, a i*i := by simp [first_sum,tiltedMass,a]
  have ch (r : ℕ) : (((P.comp (X+1)).coeff r):ℝ) = ∑ i ∈ P.support, a i*i.choose r := by
    rw [FormalChemResearch.ZZ.coeff_shift]; push_cast; rfl
  have bin (i : ℕ) : (i:ℝ)*f i = (k+1 : ℝ)*i.choose (k+1)+k*f i := by
    by_cases h : k ≤ i
    · have eq := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq i k)
      push_cast [Nat.cast_sub h] at eq
      dsimp [f]; linarith only [eq]
    · have z₁ := Nat.choose_eq_zero_of_lt (by omega : i < k)
      have z₂ := Nat.choose_eq_zero_of_lt (by omega : i < k+1)
      simp [f,z₁,z₂]
  have allSets : ∑ i ∈ P.support, a i*i*f i =
      (k+1 : ℝ)*((P.comp (X+1)).coeff (k+1)) + k*((P.comp (X+1)).coeff k : ℝ) := by
    simp only [ch, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    linear_combination a i * bin i
  rw [← z, ← num, allSets] at cov
  change first 1 P * (∑ i ∈ P.support, a i*(i.choose k : ℝ)) ≤ _ at cov
  rw [← ch] at cov
  unfold expectation
  field_simp [zpos.ne']
  nlinarith only [cov]

theorem mean_div_antitone (P : ℕ[X]) (hp : P ≠ 0) {l h : ℝ} (hl : 0 < l)
    (bound : ∀ t ∈ Icc l h, dispersion t P ≤ expectation t P) :
    AntitoneOn (fun t => expectation t P/t) (Icc l h) := by
  have der t (ht : t ∈ Icc l h) :
      HasDerivAt (fun x => expectation x P/x) ((dispersion t P-expectation t P)/t^2) t := by
    have pos := hl.trans_le ht.1
    apply ((mean_deriv P pos (partition_pos_of_ne_zero hp pos).ne').div (hasDerivAt_id t) pos.ne').congr_deriv
    dsimp; field_simp
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun t ht => (der t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (der t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(der t (interior_subset ht)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (bound _ (interior_subset ht))) (sq_nonneg _)

theorem shifted_mean_ratio (P : ℕ[X]) (k : ℕ)
    (den : 0 < (P.comp (X+1)).coeff k) :
    let b := (P.comp (X+1)).coeff
    expectation 1 P-k ≤ (k+1 : ℝ)*b (k+1)/b k :=
  (le_div_iff₀ (by exact_mod_cast den)).mpr (shifted_mean_prefix_bound P k)

theorem marked_prefix_upper (P : ℕ[X]) (hp : P ≠ 0)
    (bound : ∀ t ∈ Icc (1:ℝ) (4/3), dispersion t P ≤ expectation t P) :
    expectation (4/3) P/4 ≤ expectation 1 P/3 := by
  have anti := mean_div_antitone P hp (by norm_num : 0 < (1:ℝ)) bound
    (a := 1) (b := 4/3) (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  norm_num at anti
  linarith

theorem marked_prefix_strict (P : ℕ[X]) (hp : P ≠ 0)
    (bound : ∀ t ∈ Icc (1:ℝ) (4/3), dispersion t P ≤ expectation t P) (k : ℕ)
    (hk : (k+1 : ℝ) ≤ expectation (4/3) P/4) :
    (P.comp (X+1)).coeff k < (P.comp (X+1)).coeff (k+1) := by
  have mu : 3*(k+1 : ℝ) ≤ expectation 1 P := by linarith only [hk, marked_prefix_upper P hp bound]
  have zp := partition_pos_of_ne_zero hp (by norm_num : 0 < (1:ℝ))
  have deg : expectation 1 P ≤ P.natDegree := by
    rw [expectation, div_le_iff₀ zp, first_sum, partition_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i hi
    rw [mul_comm (P.natDegree : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_natDegree_of_mem_supp i hi)
      (by simp [tiltedMass])
  have kdeg : k ≤ P.natDegree := by exact_mod_cast (show (k:ℝ) ≤ P.natDegree by linarith)
  have bp : 0 < (P.comp (X+1)).coeff k := by
    rw [FormalChemResearch.ZZ.coeff_shift]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨P.natDegree, natDegree_mem_support_of_ne_zero hp,
      Nat.mul_pos (Nat.pos_of_ne_zero (by simpa using hp)) (Nat.choose_pos kdeg)⟩
  have mul := mul_le_mul_of_nonneg_right mu (by positivity : (0:ℝ) ≤ (P.comp (X+1)).coeff k)
  have step := shifted_mean_prefix_bound P k
  have pos : (0:ℝ) < (P.comp (X+1)).coeff k := by exact_mod_cast bp
  by_contra! bad
  have rev := mul_le_mul_of_nonneg_left (by exact_mod_cast bad :
      ((P.comp (X+1)).coeff (k+1) : ℝ) ≤ (P.comp (X+1)).coeff k) (by positivity : (0:ℝ) ≤ k+1)
  dsimp only at step
  nlinarith only [mul,step,pos,rev,mul_nonneg (by positivity : (0:ℝ) ≤ k) pos.le]

end FormalChemResearch.ZZ.Analysis
