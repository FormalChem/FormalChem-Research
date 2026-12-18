import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.QuadraticForm.Signature

namespace W4Ionization.SecondPeriod.FluorineExterior

open Finset
open scoped BigOperators

/-- 128 cells per octave, including the truncated last octave. -/
def grid (k : ℕ) : ℚ :=
  let a : ℚ := (7 / 50) * 2 ^ (k / 128)
  if k < 768 then a + (min (2 * a) 5 - a) * (k % 128 : ℕ) / 128 else 5

def screenQ (r : ℚ) : ℚ :=
  let u := (14 / 25) / (r + 14 / 25)
  (5 * u - u ^ 2 / 2) / (14 / 25)

def envelope (ell : ℕ) (τ a b : ℚ) : ℚ :=
  (ell : ℚ) * ((ell : ℚ) + 1) / (2 * b ^ 2) - 9 / a + screenQ b - τ

def cellPotential (ell : ℕ) (τ : ℚ) (k : ℕ) : ℚ :=
  let h := grid (k + 1) - grid k
  let p := envelope ell τ (grid k) (grid (k + 1))
  if 0 < p ∧ 1 / 2 ≤ p * h ^ 2 then 0 else p

def epsilon (h p : ℚ) : ℚ := max (1 / 1000) (|p| * h ^ 2)

def stiffness (k : ℕ) : ℚ := 1 / (2 * (grid (k + 1) - grid k))

def mass (ell : ℕ) (τ : ℚ) (k : ℕ) : ℚ :=
  let h := grid (k + 1) - grid k
  let p := cellPotential ell τ k
  (p - epsilon h p * |p|) * h / 6

def cellDiag (ell : ℕ) (τ : ℚ) (k : ℕ) : ℚ := stiffness k + 2 * mass ell τ k

def cellOff (ell : ℕ) (τ : ℚ) (k : ℕ) : ℚ := mass ell τ k - stiffness k

/-- Row k corresponds to node k+1. Node 0 is fixed, node 768 is free. -/
def diagonal (ell : ℕ) (τ : ℚ) (k : ℕ) : ℚ :=
  cellDiag ell τ k + if k + 1 < 768 then cellDiag ell τ (k + 1) else 0

def offDiagonal (ell : ℕ) (τ : ℚ) (k : ℕ) : ℚ :=
  if 0 < k ∧ k < 768 then cellOff ell τ k else 0

def CellValid (ell : ℕ) (τ : ℚ) (k : ℕ) : Prop :=
  let a := grid k
  let b := grid (k + 1)
  let p := cellPotential ell τ k
  0 < a ∧ a < b ∧ |p| * (1 + 1 / epsilon (b - a) p) * (b - a)^2 ≤ 2

instance (ell : ℕ) (τ : ℚ) (k : ℕ) : Decidable (CellValid ell τ k) := by
  unfold CellValid
  infer_instance

structure PivotInterval where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

def PivotInterval.lower (b : PivotInterval) : ℚ := (b.lo : ℚ) / 10^18
def PivotInterval.upper (b : PivotInterval) : ℚ := (b.hi : ℚ) / 10^18

/-- Enclose the first diagonal directly. For later pivots use both endpoints
of the preceding interval.
The sign check and the endpoint inequalities are over exact rationals. -/
def StepValid (ell : ℕ) (τ : ℚ) (bounds : ℕ → PivotInterval)
    (negative : ℕ → Bool) (k : ℕ) : Prop :=
  let curr := bounds k
  let prev := bounds (k - 1)
  let d := diagonal ell τ k
  let c := offDiagonal ell τ k
  CellValid ell τ k ∧ curr.lo ≤ curr.hi ∧
  (if negative k then curr.hi < 0 else 0 < curr.lo) ∧
  if k = 0 then curr.lower ≤ d ∧ d ≤ curr.upper
  else curr.lower ≤ d - c^2 / prev.lower ∧ d - c^2 / prev.upper ≤ curr.upper

instance (ell : ℕ) (τ : ℚ) (b : ℕ → PivotInterval) (s : ℕ → Bool) (k : ℕ) :
    Decidable (StepValid ell τ b s k) := by
  unfold StepValid
  infer_instance

theorem stitch_chunks {P : ℕ → Prop}
    (h : ∀ j : Fin 24, ∀ k : Fin 32, P (32 * j.val + k.val)) (i : Fin 768) : P i := by
  have hi : i.val / 32 < 24 := by omega
  have hk : i.val % 32 < 32 := by omega
  have he : 32 * (i.val / 32) + i.val % 32 = i.val := by omega
  simpa only [he] using h ⟨i.val / 32, hi⟩ ⟨i.val % 32, hk⟩

noncomputable section

def screening (r : ℝ) : ℝ :=
  let u := (14 / 25) / (r + 14 / 25)
  (5 * u - u ^ 2 / 2) / (14 / 25)

def potential (ell : ℕ) (r : ℝ) : ℝ :=
  (ell : ℝ) * ((ell : ℝ) + 1) / (2 * r^2) - 9 / r + screening r

private theorem screen_cast (r : ℚ) : (screenQ r : ℝ) = screening r := by
  unfold screenQ screening
  push_cast
  rfl

private theorem screening_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ screening r := by
  have hs : (0 : ℝ) < 14 / 25 := by norm_num
  have hu : 0 ≤ (14 / 25 : ℝ) / (r + 14 / 25) := by positivity
  have hu1 : (14 / 25 : ℝ) / (r + 14 / 25) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  unfold screening
  apply div_nonneg _ hs.le
  nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1)]

theorem tail_gap (ell : ℕ) {r τ : ℝ} (hr : 5 ≤ r) (hτ : τ ≤ -1813/1000) :
    13/1000 ≤ potential ell r - τ := by
  have hr0 : 0 < r := by linarith
  have hC : 9 / r ≤ (9 / 5 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr
  have ha : 0 ≤ (ell : ℝ) * ((ell : ℝ) + 1) / (2*r^2) := by positivity
  have hs := screening_nonneg r hr0.le
  unfold potential
  linarith

theorem potential_mono_ell {ell₀ ell : ℕ} (h : ell₀ ≤ ell) (r : ℝ) :
    potential ell₀ r ≤ potential ell r := by
  have h1 : (ell₀ : ℝ) ≤ (ell : ℝ) := by exact_mod_cast h
  have h2 : (ell₀ : ℝ) * ((ell₀ : ℝ) + 1) ≤ (ell : ℝ) * ((ell : ℝ) + 1) :=
    mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  unfold potential
  linarith [div_le_div_of_nonneg_right h2 (show 0 ≤ 2*r^2 by positivity)]

private theorem screening_antitone {r b : ℝ} (hr : 0 < r) (hrb : r ≤ b) :
    screening b ≤ screening r := by
  let u : ℝ := (14/25) / (r + 14/25)
  let v : ℝ := (14/25) / (b + 14/25)
  have hu : u ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hvu : v ≤ u := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  change (5*v - v^2/2) / (14/25) ≤ (5*u - u^2/2) / (14/25)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.mpr hvu) (show 0 ≤ 10-u-v by linarith)]

theorem cellPotential_le (ell : ℕ) (τ : ℚ) {k : ℕ} {r : ℝ}
    (ha : 0 < grid k) (har : (grid k : ℝ) ≤ r) (hrb : r ≤ (grid (k+1) : ℝ)) :
    (cellPotential ell τ k : ℝ) ≤ potential ell r - τ := by
  have ha' : (0 : ℝ) < grid k := by exact_mod_cast ha
  have hr : 0 < r := ha'.trans_le har
  have hB : (0 : ℝ) < grid (k+1) := hr.trans_le hrb
  have hA : (ell:ℝ)*((ell:ℝ)+1)/(2*(grid (k+1):ℝ)^2) ≤ (ell:ℝ)*((ell:ℝ)+1)/(2*r^2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hrb) (show 0 ≤ (grid (k+1):ℝ) + r by positivity)])
  have hC : 9 / r ≤ 9 / (grid k : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) ha' har
  have hS := screening_antitone hr hrb
  have he : (envelope ell τ (grid k) (grid (k+1)) : ℝ) ≤ potential ell r - τ := by
    unfold envelope potential
    push_cast
    rw [screen_cast]
    linarith
  simp only [cellPotential]
  split_ifs with hp
  · rw [Rat.cast_zero]
    exact (show (0 : ℝ) ≤ (envelope ell τ (grid k) (grid (k + 1)) : ℝ) by
      exact_mod_cast hp.1.le).trans he
  · exact he

def pivot (d c : ℕ → ℝ) : ℕ → ℝ
  | 0 => d 0
  | k + 1 => d (k+1) - c (k+1)^2 / pivot d c k

private theorem schur_mono {d c x y : ℝ} (hxy : x ≤ y)
    (hs : 0 < x ∨ y < 0) : d - c^2 / x ≤ d - c^2 / y := by
  have hprod : 0 < x*y := by
    rcases hs with hx | hy
    · exact mul_pos hx (hx.trans_le hxy)
    · exact mul_pos_of_neg_of_neg (hxy.trans_lt hy) hy
  have hx : x ≠ 0 := by rintro rfl; simp at hprod
  have hy : y ≠ 0 := by rintro rfl; simp at hprod
  have hdiv : c^2 / y ≤ c^2 / x := by
    apply (le_of_mul_le_mul_right ?_ hprod)
    calc
      c^2 / y * (x*y) = c^2*x := by field_simp
      _ ≤ c^2*y := mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
      _ = c^2 / x * (x*y) := by field_simp
  linarith

private theorem interval_sign (bounds : ℕ → PivotInterval) (negative : ℕ → Bool)
    {ell τ k} (h : StepValid ell τ bounds negative k) :
    (if negative k then ((bounds k).upper : ℝ) < 0 else 0 < ((bounds k).lower : ℝ)) := by
  have h' := h.2.2.1
  cases hs : negative k with
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at h' ⊢
    unfold PivotInterval.lower
    push_cast
    exact div_pos (by exact_mod_cast h') (by positivity)
  | true =>
    simp only [hs, ↓reduceIte] at h' ⊢
    unfold PivotInterval.upper
    push_cast
    exact div_neg_of_neg_of_pos (by exact_mod_cast h') (by positivity)

theorem pivot_interval {ell : ℕ} {τ : ℚ} {bounds : ℕ → PivotInterval}
    {negative : ℕ → Bool} (h : ∀ i : Fin 768, StepValid ell τ bounds negative i)
    (k : ℕ) (hk : k < 768) :
    ((bounds k).lower : ℝ) ≤ pivot (fun i => diagonal ell τ i) (fun i => offDiagonal ell τ i) k ∧
    pivot (fun i => diagonal ell τ i) (fun i => offDiagonal ell τ i) k ≤ ((bounds k).upper : ℝ) := by
  induction k with
  | zero =>
    have step := (h ⟨0, hk⟩).2.2.2
    rw [ite_eq_left rfl] at step
    exact ⟨(Rat.cast_le (K := ℝ)).2 step.1, (Rat.cast_le (K := ℝ)).2 step.2⟩
  | succ k ih =>
    have step := (h ⟨k+1, hk⟩).2.2.2
    rw [ite_eq_right (Nat.succ_ne_zero k)] at step
    have hlo' := (Rat.cast_le (K := ℝ)).2 step.1
    have hhi' := (Rat.cast_le (K := ℝ)).2 step.2
    push_cast at hlo' hhi'
    obtain ⟨hl, hu⟩ := ih (by omega)
    have hs := interval_sign bounds negative (h ⟨k, by omega⟩)
    have hsign : (0 : ℝ) < (bounds k).lower ∨ ((bounds k).upper : ℝ) < 0 := by
      cases hn : negative k with
      | false => exact Or.inl (by simpa only [hn, Bool.false_eq_true, ↓reduceIte] using hs)
      | true => exact Or.inr (by simpa only [hn, ↓reduceIte] using hs)
    rw [pivot]
    refine ⟨hlo'.trans (schur_mono hl ?_), (schur_mono hu ?_).trans hhi'⟩
    · exact hsign.imp_right (hu.trans_lt ·)
    · exact hsign.imp_left (·.trans_le hl)

theorem pivot_sign {ell : ℕ} {τ : ℚ} {bounds : ℕ → PivotInterval}
    {negative : ℕ → Bool} (h : ∀ i : Fin 768, StepValid ell τ bounds negative i)
    (k : Fin 768) :
    let p := pivot (fun i => diagonal ell τ i) (fun i => offDiagonal ell τ i) k
    p ≠ 0 ∧ (p < 0 ↔ negative k = true) := by
  obtain ⟨hl, hu⟩ := pivot_interval h k k.isLt
  have hs := interval_sign bounds negative (h k)
  cases hn : negative k with
  | false =>
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at hs
    have hpos := hs.trans_le hl
    exact ⟨ne_of_gt hpos, by simp [not_lt_of_gt hpos]⟩
  | true =>
    simp only [hn, ↓reduceIte] at hs
    have hneg := hu.trans_lt hs
    exact ⟨ne_of_lt hneg, by simp [hneg]⟩

private def coordinate (n i : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  if h : i < n then LinearMap.proj ⟨i, h⟩ else 0

@[simp] private theorem coordinate_apply {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    coordinate n i x = x i := by simp [coordinate, i.isLt]

@[simp] private theorem coordinate_end (n : ℕ) (x : Fin n → ℝ) :
    coordinate n n x = 0 := by simp [coordinate]

def tridiagonal (n : ℕ) (d c : ℕ → ℝ) : QuadraticForm ℝ (Fin n → ℝ) :=
  ∑ k ∈ range n, (d k • QuadraticMap.linMulLin (coordinate n k) (coordinate n k) +
    (2 * c k) • QuadraticMap.linMulLin (coordinate n (k-1)) (coordinate n k))

theorem tridiagonal_apply (n : ℕ) (d c : ℕ → ℝ) (x : Fin n → ℝ) :
    tridiagonal n d c x =
      ∑ k ∈ range n, (d k * (coordinate n k x)^2 +
        2 * c k * coordinate n (k-1) x * coordinate n k x) := by
  simp [tridiagonal, pow_two, mul_assoc]

private def upper (n : ℕ) (p c : ℕ → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun i => coordinate n i + (c (i.val+1) / p i) • coordinate n (i.val+1)

private theorem upper_apply (n : ℕ) (p c : ℕ → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    upper n p c x i = coordinate n i x + (c (i.val+1) / p i) * coordinate n (i.val+1) x := by
  simp [upper]

private theorem upper_injective (n : ℕ) (p c : ℕ → ℝ) : Function.Injective (upper n p c) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hz : upper n p c x = 0 := LinearMap.mem_ker.mp hx
  have descend (k j : ℕ) (hk : n ≤ j + k) : coordinate n j x = 0 := by
    induction k generalizing j with
    | zero => simp [coordinate, show ¬ j < n by omega]
    | succ k ih =>
      by_cases hj : j < n
      · have he := congrFun hz ⟨j, hj⟩
        rw [upper_apply] at he
        have hf := ih (j+1) (by omega)
        simpa [hf] using he
      · simp [coordinate, hj]
  funext i
  simpa using descend n i (by omega)

private theorem sum_shift {f : ℕ → ℝ} (n : ℕ) (h0 : f 0 = 0) (hn : f n = 0) :
    (∑ k ∈ range n, f (k+1)) = ∑ k ∈ range n, f k := by
  have h₁ := sum_range_succ' f n
  have h₂ := sum_range_succ f n
  rw [h0, add_zero] at h₁
  rw [hn, add_zero] at h₂
  exact h₁.symm.trans h₂

theorem ldl_inertia (n : ℕ) (d c : ℕ → ℝ) (hzero : c 0 = 0)
    (h : ∀ k : Fin n, pivot d c k ≠ 0) :
    sigNeg (tridiagonal n d c) = {k : Fin n | pivot d c k < 0}.ncard := by
  apply QuadraticForm.sigNeg_of_equiv_weightedSumSquares
  refine ⟨{ toLinearEquiv := LinearEquiv.ofInjectiveEndo _ (upper_injective n (pivot d c) c)
            map_app' := ?_ }⟩
  intro x
  let p := pivot d c
  let y (i : ℕ) := coordinate n i x
  let edge (i : ℕ) := (d i - p i) * (y i)^2 + 2*c i*y (i-1)*y i
  have hshift := sum_shift (f := edge) n (by simp [edge, p, pivot, hzero])
    (by simp [edge, y])
  have hsum : (∑ i : Fin n, p i * (upper n p c x i * upper n p c x i)) =
      ∑ i ∈ range n, (p i * (y i)^2 + edge (i+1)) := by
    calc
      _ = ∑ i : Fin n, (p i * (y i)^2 + edge (i.val+1)) := by
        apply sum_congr rfl
        intro i _
        have hp := h i
        rw [upper_apply]
        change p i * ((y i + c (i.val+1) / p i * y (i.val+1)) *
          (y i + c (i.val+1) / p i * y (i.val+1))) = _
        simp only [edge, p, pivot.eq_2, Nat.add_sub_cancel]
        field_simp [hp]
        ring
      _ = _ := by
        rw [sum_fin_eq_sum_range]
        apply sum_congr rfl
        intro i hi
        rw [dite_eq_left (mem_range.mp hi)]
  change QuadraticMap.weightedSumSquares ℝ (fun i : Fin n => p i)
      (LinearEquiv.ofInjectiveEndo _ (upper_injective n p c) x) = _
  rw [QuadraticMap.weightedSumSquares_apply, LinearEquiv.coe_ofInjectiveEndo]
  simp only [smul_eq_mul]
  rw [hsum, sum_add_distrib, hshift, ← sum_add_distrib, tridiagonal_apply]
  apply sum_congr rfl
  intro i _
  dsimp [edge, y]
  ring

def comparisonMatrix (ell : ℕ) (τ : ℚ) : QuadraticForm ℝ (Fin 768 → ℝ) :=
  tridiagonal 768 (fun i => diagonal ell τ i) (fun i => offDiagonal ell τ i)

theorem certified_inertia {ell : ℕ} {τ : ℚ} {bounds : ℕ → PivotInterval}
    {negative : ℕ → Bool} (h : ∀ i : Fin 768, StepValid ell τ bounds negative i) :
    sigNeg (comparisonMatrix ell τ) = {i : Fin 768 | negative i = true}.ncard := by
  rw [comparisonMatrix, ldl_inertia _ _ _ (by simp [offDiagonal]) (fun i => (pivot_sign h i).1)]
  congr 1
  ext i
  exact (pivot_sign h i).2

open MeasureTheory Set intervalIntegral

private theorem integral_shift_sq {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) (hg2 : IntervalIntegrable (fun r => g r ^ 2) volume a b)
    (c : ℝ) :
    (∫ r in a..b, (g r - c)^2) =
      (∫ r in a..b, g r ^ 2) - 2*c*(∫ r in a..b, g r) + (b-a)*c^2 := by
  have hc : IntervalIntegrable (fun _ : ℝ => c^2) volume a b := intervalIntegrable_const
  calc
    _ = ∫ r in a..b, (g r ^ 2 - (2*c)*g r) + c^2 := by
      apply integral_congr
      intro r _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hg2.sub (hg.const_mul (2*c))) hc,
        intervalIntegral.integral_sub hg2 (hg.const_mul (2*c)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]

private theorem integral_shift_integrable {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) (hg2 : IntervalIntegrable (fun r => g r ^ 2) volume a b)
    (c : ℝ) : IntervalIntegrable (fun r => (g r - c)^2) volume a b := by
  convert (hg2.sub (hg.const_mul (2*c))).add
    (intervalIntegrable_const (c := c^2)) using 1
  ext r
  ring

private theorem integral_square_bound {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun r => g r ^ 2) volume a b) :
    (∫ r in a..b, g r)^2 ≤ (b-a)*(∫ r in a..b, g r ^ 2) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have hh : 0 < b-a := sub_pos.mpr h
  let A := ∫ r in a..b, g r
  have H := integral_nonneg_of_forall (μ := volume) (f := fun r => (g r - A/(b-a))^2) h.le
    (fun r => sq_nonneg _)
  rw [integral_shift_sq hg hg2] at H
  have hmul := mul_nonneg hh.le H
  have he : (b-a)*((∫ r in a..b, g r ^ 2) - 2*(A/(b-a))*A + (b-a)*(A/(b-a))^2) =
      (b-a)*(∫ r in a..b, g r ^ 2) - A^2 := by
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ hmul)

private theorem bubble_sq_integral {a b : ℝ} (hab : a < b) {w z : ℝ → ℝ}
    (hwa : w a = 0) (hwb : w b = 0)
    (hw2 : IntervalIntegrable (fun r => w r ^ 2) volume a b)
    (hz : IntervalIntegrable z volume a b)
    (hz2 : IntervalIntegrable (fun r => z r ^ 2) volume a b)
    (hFTC : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∫ r in x..y, z r = w y - w x) :
    (∫ r in a..b, w r ^ 2) ≤ (b-a)^2/4 * (∫ r in a..b, z r ^ 2) := by
  let E := ∫ r in a..b, z r ^ 2
  have hE : 0 ≤ E := integral_nonneg_of_forall hab.le (fun _ => sq_nonneg _)
  have hbound : ∀ r ∈ Icc a b, w r ^ 2 ≤ (b-a)/4 * E := by
    intro r hr
    have hL : uIcc a r ⊆ uIcc a b := by
      rw [uIcc_of_le hr.1, uIcc_of_le hab.le]
      exact Icc_subset_Icc le_rfl hr.2
    have hR : uIcc r b ⊆ uIcc a b := by
      rw [uIcc_of_le hr.2, uIcc_of_le hab.le]
      exact Icc_subset_Icc hr.1 le_rfl
    have hl := integral_square_bound hr.1 (hz.mono_set hL) (hz2.mono_set hL)
    have hR' := integral_square_bound hr.2 (hz.mono_set hR) (hz2.mono_set hR)
    rw [hFTC a ⟨le_rfl, hab.le⟩ r hr, hwa, sub_zero] at hl
    rw [hFTC r hr b ⟨hab.le, le_rfl⟩, hwb, zero_sub, neg_sq] at hR'
    have hs : (∫ x in a..r, z x^2) + (∫ x in r..b, z x^2) = E :=
      integral_add_adjacent_intervals (hz2.mono_set hL) (hz2.mono_set hR)
    have hcross : (b-a)*w r^2 ≤ (r-a)*(b-r)*E := by
      nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hr.2),
        mul_le_mul_of_nonneg_left hR' (sub_nonneg.mpr hr.1),
        congrArg (fun x => (r-a)*(b-r)*x) hs]
    have hproduct : (r-a)*(b-r) ≤ (b-a)^2/4 := by nlinarith [sq_nonneg (2*r-a-b)]
    have hh : 0 < b-a := sub_pos.mpr hab
    apply le_of_mul_le_mul_left _ hh
    calc
      _ ≤ (r-a)*(b-r)*E := hcross
      _ ≤ (b-a)^2/4 * E := mul_le_mul_of_nonneg_right hproduct hE
      _ = _ := by ring
  calc
    _ ≤ ∫ _ in a..b, (b-a)/4 * E :=
      integral_mono_on hab.le hw2 intervalIntegrable_const hbound
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private theorem affine_mass {a b x y : ℝ} (hab : a < b) :
    (∫ r in a..b, (x + ((y-x)/(b-a))*(r-a))^2) =
      (b-a)/3 * (x^2 + x*y + y^2) := by
  let m := (y-x)/(b-a)
  let F (r : ℝ) := x^2*(r-a) + (x*m)*(r-a)^2 + (m^2/3)*(r-a)^3
  have hD (r : ℝ) : HasDerivAt F ((x + m*(r-a))^2) r := by
    have ht := (hasDerivAt_id r).sub_const a
    convert ((HasDerivAt.const_mul (x^2) ht).add (HasDerivAt.const_mul (x*m) (ht.pow 2))).add
      (HasDerivAt.const_mul (m^2/3) (ht.pow 3)) using 1
    · funext t
      dsimp [F]
    · norm_num [id_eq]
      all_goals ring
  have hcont : Continuous (fun r : ℝ => (x + m*(r-a))^2) := by fun_prop
  change (∫ r in a..b, (x + m*(r-a))^2) = _
  rw [integral_eq_sub_of_hasDerivAt (fun r _ => hD r) (hcont.intervalIntegrable a b)]
  have hh : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
  dsimp only [F, m]
  field_simp
  ring

private theorem remainder_pointwise (p e v w : ℝ) (he : 0 < e) :
    (p - e * |p|)*v^2 - (|p| * (1 + 1/e))*w^2 ≤ p*(v+w)^2 := by
  have hplus : 0 ≤ e*v^2 + 2*v*w + w^2/e := by
    apply nonneg_of_mul_nonneg_right _ he
    calc
      0 ≤ (e*v+w)^2 := sq_nonneg _
      _ = e*(e*v^2 + 2*v*w + w^2/e) := by field_simp; ring
  have hminus : 0 ≤ e*v^2 - 2*v*w + w^2/e := by
    apply nonneg_of_mul_nonneg_right _ he
    calc
      0 ≤ (e*v-w)^2 := sq_nonneg _
      _ = e*(e*v^2 - 2*v*w + w^2/e) := by field_simp; ring
  by_cases hp : 0 ≤ p
  · rw [abs_of_nonneg hp]
    have hp' := mul_nonneg hp hplus
    have hw := mul_nonneg hp (sq_nonneg w)
    have heq : p * (w^2 / e) = (p * (1/e)) * w^2 := by ring
    nlinarith
  · rw [abs_of_neg (lt_of_not_ge hp)]
    have hp' := mul_nonneg (show 0 ≤ -p by linarith) hminus
    have heq : -p * (w^2 / e) = (-p * (1/e)) * w^2 := by ring
    nlinarith

/-- Energy comparison on a cell with an affine interpolant and a Dirichlet bubble.
The energy of the bubble pays for the mass correction. -/
theorem interpolation_remainder {a b p e : ℝ} (hab : a < b) (he : 0 < e)
    (hloss : |p| * (1 + 1/e)*(b-a)^2 ≤ 2)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun r => g r ^ 2) volume a b)
    (hFTC : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∫ r in x..y, g r = f y - f x) :
    (f b-f a)^2/(2*(b-a)) +
        (p-e * |p|)*(b-a)/3 * ((f a)^2 + f a*f b + (f b)^2) ≤
      ∫ r in a..b, (g r)^2/2 + p*(f r)^2 := by
  let m := (f b-f a)/(b-a)
  let v (r : ℝ) := f a + m*(r-a)
  let w (r : ℝ) := f r - v r
  let z (r : ℝ) := g r - m
  let L := |p| * (1+1/e)
  let B := ∫ r in a..b, z r ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hh : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hv : Continuous v := by dsimp [v]; fun_prop
  have hw : ContinuousOn w (Icc a b) := hf.sub hv.continuousOn
  have hw2 : IntervalIntegrable (fun r => w r ^ 2) volume a b :=
    (hw.pow 2).intervalIntegrable_of_Icc hab.le
  have hf2 : IntervalIntegrable (fun r => f r ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab.le
  have hz := hg.sub (intervalIntegrable_const (c := m))
  have hz2 := integral_shift_integrable hg hg2 m
  have hwa : w a = 0 := by simp [w, v]
  have hwb : w b = 0 := by
    dsimp [w, v, m]
    field_simp
    ring
  have hFTC' : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∫ r in x..y, z r = w y - w x := by
    intro x hx y hy
    have hsub : uIcc x y ⊆ uIcc a b := by
      rw [uIcc_of_le hab.le]
      exact uIcc_subset_Icc hx hy
    rw [show (∫ r in x..y, z r) = ∫ r in x..y, g r - m by rfl,
      intervalIntegral.integral_sub (hg.mono_set hsub) intervalIntegrable_const,
      hFTC x hx y hy, intervalIntegral.integral_const, smul_eq_mul]
    dsimp [w, v]
    ring
  have hbubble := bubble_sq_integral hab hwa hwb hw2 hz hz2 hFTC'
  have hB : 0 ≤ B := integral_nonneg_of_forall hab.le (fun _ => sq_nonneg _)
  have hpay : L*(∫ r in a..b, w r ^ 2) ≤ B/2 := by
    calc
      _ ≤ L*((b-a)^2/4*B) := mul_le_mul_of_nonneg_left hbubble hL
      _ = (L*(b-a)^2/4)*B := by ring
      _ ≤ (1/2)*B := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hB
      _ = _ := by ring
  have hv2 : IntervalIntegrable (fun r => v r ^ 2) volume a b :=
    (hv.pow 2).intervalIntegrable a b
  have hmass : (p-e * |p|)*(∫ r in a..b, v r ^ 2) -
      L*(∫ r in a..b, w r ^ 2) ≤ p*(∫ r in a..b, f r ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hv2.const_mul _) (hw2.const_mul _)]
    apply integral_mono_on hab.le
      ((hv2.const_mul _).sub (hw2.const_mul _))
      (hf2.const_mul _)
    intro r _
    have heq : v r + w r = f r := by dsimp [w]; ring
    simpa only [L, heq] using remainder_pointwise p e (v r) (w r) he
  have hkin : B = (∫ r in a..b, g r ^ 2) - (f b-f a)^2/(b-a) := by
    dsimp only [B, z]
    rw [integral_shift_sq hg hg2, hFTC a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩]
    dsimp [m]
    field_simp
    ring
  rw [intervalIntegral.integral_add (by simpa only [div_eq_mul_inv] using hg2.mul_const (2⁻¹ : ℝ))
    (hf2.const_mul p)]
  simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [show (∫ r in a..b, v r ^ 2) = (b-a)/3*((f a)^2+f a*f b+(f b)^2) from affine_mass hab] at hmass
  simp only [div_eq_mul_inv, mul_inv_rev] at hkin hmass hpay ⊢
  nlinarith

def innerRadius : ℝ := 7/50

private theorem grid_start : (grid 0 : ℝ) = innerRadius := by norm_num [grid, innerRadius]
private theorem grid_end : (grid 768 : ℝ) = 5 := by norm_num [grid]

private theorem grid_mono {ell τ} (h : ∀ i : Fin 768, CellValid ell τ i) :
    Monotone grid := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hk : k < 768
  · exact (h ⟨k, hk⟩).2.1.le
  · have hk' : ¬ k + 1 < 768 := by omega
    simp [grid, hk, hk']

def samples (f : ℝ → ℝ) (k : Fin 768) : ℝ := f (grid (k.val+1))

private theorem comparisonMatrix_assembled (ell : ℕ) (τ : ℚ) {f : ℝ → ℝ}
    (hf : f innerRadius = 0) :
    comparisonMatrix ell τ (samples f) = ∑ k ∈ range 768,
      ((cellDiag ell τ k : ℝ) * ((f (grid k))^2+(f (grid (k+1)))^2) +
        2*(cellOff ell τ k : ℝ)*f (grid k)*f (grid (k+1))) := by
  let u (k : ℕ) := f (grid k : ℝ)
  let D (k : ℕ) : ℝ := cellDiag ell τ k
  let C (k : ℕ) : ℝ := cellOff ell τ k
  let firstDiag (k : ℕ) := if k < 768 then D k * (u k)^2 else 0
  have hu0 : u 0 = 0 := by simpa only [u, grid_start] using hf
  have hshift := sum_shift (f := firstDiag) 768 (by simp [firstDiag, hu0])
    (by simp [firstDiag])
  have hstep :
      (∑ k ∈ range 768, ((diagonal ell τ k : ℝ) * (coordinate 768 k (samples f))^2 +
        2*(offDiagonal ell τ k : ℝ) * coordinate 768 (k-1) (samples f) *
          coordinate 768 k (samples f))) =
      ∑ k ∈ range 768, (D k * (u (k+1))^2 + 2*C k*u k*u (k+1) + firstDiag (k+1)) := by
    apply sum_congr rfl
    intro k hk
    have hk' : k < 768 := mem_range.mp hk
    have hval : coordinate 768 k (samples f) = u (k+1) := by simp [coordinate, hk', samples, u]
    have hdiag : (diagonal ell τ k : ℝ) = D k + if k+1 < 768 then D (k+1) else 0 := by
      unfold diagonal D
      push_cast
      split_ifs <;> simp
    rw [hval, hdiag]
    have hcross : 2*(offDiagonal ell τ k : ℝ) * coordinate 768 (k-1) (samples f) =
        2*C k*u k := by
      by_cases hk0 : 0 < k
      · have hk1 : k-1 < 768 := by omega
        have hs : k-1+1 = k := by omega
        simp [offDiagonal, hk0, hk', coordinate, hk1, samples, hs, C, u]
      · have hz : k = 0 := by omega
        simp [hz, hu0, offDiagonal]
    rw [mul_assoc, ← mul_assoc (2 * (offDiagonal ell τ k : ℝ)), hcross]
    unfold firstDiag
    split_ifs <;> ring
  rw [comparisonMatrix, tridiagonal_apply, hstep, sum_add_distrib, hshift, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [show firstDiag k = D k * (u k)^2 from ite_eq_left (mem_range.mp hk)]
  dsimp [D, C, u]
  ring

private theorem cell_matrix_le {ell τ k} (h : CellValid ell τ k) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (grid k : ℝ) (grid (k+1) : ℝ)))
    (hg : IntervalIntegrable g volume (grid k : ℝ) (grid (k+1) : ℝ))
    (hg2 : IntervalIntegrable (fun r => g r ^ 2) volume (grid k : ℝ) (grid (k+1) : ℝ))
    (hFTC : ∀ x ∈ Icc (grid k : ℝ) (grid (k+1) : ℝ),
      ∀ y ∈ Icc (grid k : ℝ) (grid (k+1) : ℝ), ∫ r in x..y, g r = f y - f x) :
    (cellDiag ell τ k : ℝ) * ((f (grid k))^2+(f (grid (k+1)))^2) +
      2*(cellOff ell τ k : ℝ)*f (grid k)*f (grid (k+1)) ≤
        ∫ r in (grid k : ℝ)..(grid (k+1) : ℝ), (g r)^2/2 + (potential ell r - τ)*(f r)^2 := by
  let a : ℝ := grid k
  let b : ℝ := grid (k+1)
  let p : ℝ := cellPotential ell τ k
  let e : ℝ := epsilon (grid (k+1) - grid k) (cellPotential ell τ k)
  have ha : 0 < a := (Rat.cast_pos (K := ℝ)).2 h.1
  have hab : a < b := (Rat.cast_lt (K := ℝ)).2 h.2.1
  have he : 0 < e := by
    apply (Rat.cast_pos (K := ℝ)).2
    unfold epsilon
    exact (by norm_num : (0 : ℚ) < 1/1000).trans_le (le_max_left _ _)
  have hR := (Rat.cast_le (K := ℝ)).2 h.2.2
  push_cast at hR
  have hrem := interpolation_remainder hab he hR hf hg hg2 hFTC
  have hpot : ContinuousOn (fun r : ℝ => potential ell r - (τ : ℝ)) (Icc a b) := by
    unfold potential screening
    have h₁ (r : ℝ) (hr : r ∈ Icc a b) : r ≠ 0 := ne_of_gt (ha.trans_le hr.1)
    have h₂ (r : ℝ) (hr : r ∈ Icc a b) : r + 14/25 ≠ 0 := by
      have := ha.trans_le hr.1
      linarith
    have h₃ (r : ℝ) (hr : r ∈ Icc a b) : 2 * r^2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero _ (h₁ r hr))
    fun_prop (disch := first | exact h₁ _ ‹_› | exact h₂ _ ‹_› | exact h₃ _ ‹_› | norm_num)
  have hkin : IntervalIntegrable (fun r => (g r)^2/2) volume a b :=
    by simpa only [div_eq_mul_inv] using hg2.mul_const (2⁻¹ : ℝ)
  have hmass : IntervalIntegrable (fun r => p*(f r)^2) volume a b :=
    ((hf.pow 2).intervalIntegrable_of_Icc hab.le).const_mul p
  have henergy : (∫ r in a..b, (g r)^2/2 + p*(f r)^2) ≤
      ∫ r in a..b, (g r)^2/2 + (potential ell r - τ)*(f r)^2 := by
    apply integral_mono_on hab.le (hkin.add hmass)
      (hkin.add ((hpot.mul (hf.pow 2)).intervalIntegrable_of_Icc hab.le))
    intro r hr
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right (cellPotential_le ell τ h.1 hr.1 hr.2) (sq_nonneg _)) _
  have hEq : (cellDiag ell τ k : ℝ) * ((f a)^2+(f b)^2) +
      2*(cellOff ell τ k : ℝ)*f a*f b =
      (f b-f a)^2/(2*(b-a)) + (p-e * |p|)*(b-a)/3*((f a)^2+f a*f b+(f b)^2) := by
    unfold cellDiag cellOff stiffness mass
    push_cast
    change (1/(2*(b-a)) + 2*((p-e * |p|)*(b-a)/6)) * ((f a)^2+(f b)^2) +
      2*((p-e * |p|)*(b-a)/6 - 1/(2*(b-a)))*f a*f b = _
    ring
  rw [hEq]
  exact hrem.trans henergy

private theorem memLp_interval {g : ℝ → ℝ} {a b : ℝ} (ha : innerRadius ≤ a)
    (_hab : a ≤ b) (hg : MemLp g 2 (volume.restrict (Ioi innerRadius))) :
    MemLp g 2 (volume.restrict (Ioc a b)) :=
  hg.mono_measure (Measure.restrict_mono_set _ (fun _ hx => ha.trans_lt hx.1))

private theorem derivative_integrable {g : ℝ → ℝ} {a b : ℝ} (ha : innerRadius ≤ a)
    (hab : a ≤ b) (hg : MemLp g 2 (volume.restrict (Ioi innerRadius))) :
    IntervalIntegrable g volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((memLp_interval ha hab hg).integrable (by norm_num))

/-- Pairs of continuous representatives and their weak radial derivatives.
The primitive identity fixes the derivative almost everywhere and gives the
Dirichlet trace at the inner radius. -/
def radialDomain : Submodule ℝ ((ℝ → ℝ) × (ℝ → ℝ)) where
  carrier := {fg | fg.1 innerRadius = 0 ∧ ContinuousOn fg.1 (Ici innerRadius) ∧
    MemLp fg.1 2 (volume.restrict (Ioi innerRadius)) ∧
    MemLp fg.2 2 (volume.restrict (Ioi innerRadius)) ∧
    ∀ a b : ℝ, innerRadius ≤ a → a ≤ b → ∫ r in a..b, fg.2 r = fg.1 b - fg.1 a}
  zero_mem' := by
    simp
    exact continuous_const.continuousOn
  add_mem' := by
    rintro ⟨f,g⟩ ⟨u,v⟩ ⟨h0,hf,hf2,hg,hF⟩ ⟨hu0,hu,hu2,hv,hU⟩
    change f innerRadius = 0 at h0
    change u innerRadius = 0 at hu0
    dsimp only at hF hU
    refine ⟨by change f innerRadius + u innerRadius = 0; rw [h0, hu0, add_zero],
      hf.add hu, hf2.add hu2, hg.add hv, ?_⟩
    intro a b ha hab
    change (∫ r in a..b, g r + v r) = f b + u b - (f a + u a)
    rw [intervalIntegral.integral_add (derivative_integrable ha hab hg) (derivative_integrable ha hab hv),
      hF a b ha hab, hU a b ha hab]
    ring
  smul_mem' := by
    rintro c ⟨f,g⟩ ⟨h0,hf,hf2,hg,hF⟩
    change f innerRadius = 0 at h0
    dsimp only at hF
    refine ⟨by change c*f innerRadius = 0; rw [h0, mul_zero],
      hf.const_smul c, hf2.const_smul c, hg.const_smul c, ?_⟩
    intro a b ha hab
    change (∫ r in a..b, c*g r) = c*f b - c*f a
    rw [intervalIntegral.integral_const_mul, hF a b ha hab, mul_sub]

abbrev RadialState := ↥radialDomain

def radialDensity (ell : ℕ) (τ : ℝ) (fg : RadialState) (r : ℝ) : ℝ :=
  (fg.val.2 r)^2/2 + (potential ell r - τ)*(fg.val.1 r)^2

def radialEnergy (ell : ℕ) (τ : ℝ) (fg : RadialState) : ℝ :=
  ∫ r in Ioi innerRadius, radialDensity ell τ fg r

theorem radialDensity_integrable (ell : ℕ) (τ : ℝ) (fg : RadialState) :
    IntegrableOn (radialDensity ell τ fg) (Ioi innerRadius) := by
  obtain ⟨_, _, hf, hg, _⟩ := fg.property
  have hb : (0 : ℝ) < innerRadius := by norm_num [innerRadius]
  let A : ℝ := (ell:ℝ)*((ell:ℝ)+1)/(2*innerRadius^2)
  have hmeas : Measurable (fun r : ℝ => potential ell r - τ) := by
    unfold potential screening
    fun_prop
  have hbd : ∀ᵐ r ∂volume.restrict (Ioi innerRadius),
      ‖potential ell r - τ‖ ≤ A + 9/innerRadius + screening innerRadius + |τ| := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with r hr
    have hr' : innerRadius < r := hr
    have hr0 := hb.trans hr'
    have ha₀ : 0 ≤ (ell:ℝ)*((ell:ℝ)+1)/(2*r^2) := by positivity
    have ha : (ell:ℝ)*((ell:ℝ)+1)/(2*r^2) ≤ A := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hr'.le) (show 0 ≤ r+innerRadius by positivity)]
    have hc := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 9 by norm_num) hb hr'.le
    have hc₀ : (0 : ℝ) ≤ 9/r := by positivity
    have hs := screening_antitone hb hr'.le
    have hs₀ := screening_nonneg r hr0.le
    rw [Real.norm_eq_abs, abs_le]
    unfold potential
    constructor <;> linarith [le_abs_self τ, neg_abs_le τ]
  exact (by simpa only [div_eq_mul_inv] using hg.integrable_sq.mul_const (2⁻¹ : ℝ) :
    Integrable (fun r => (fg.val.2 r)^2/2) (volume.restrict (Ioi innerRadius))).add
      (hf.integrable_sq.bdd_mul hmeas.aestronglyMeasurable hbd)

private theorem sample_interval {ell : ℕ} {τ : ℚ}
    (fg : RadialState) {a b : ℝ} (ha : innerRadius ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (radialDensity ell τ fg) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((radialDensity_integrable ell τ fg).mono_set (fun _ hr => ha.trans_lt hr.1))

/-- Neumann bracketing at 5 followed by nodal interpolation on the finite part. -/
theorem exterior_matrix_comparison {ell : ℕ} {τ : ℚ}
    (hτ : (τ : ℝ) ≤ -1813/1000) (h : ∀ k : Fin 768, CellValid ell τ k)
    (fg : RadialState) : comparisonMatrix ell τ (samples fg.val.1) ≤ radialEnergy ell τ fg := by
  obtain ⟨h0, hf, _, hg, hFTC⟩ := fg.property
  have hm : Monotone (fun k : ℕ => (grid k : ℝ)) := by
    intro i j hij
    exact (Rat.cast_le (K := ℝ)).2 (grid_mono h hij)
  have hs (k : ℕ) : innerRadius ≤ (grid k : ℝ) := by
    rw [← grid_start]
    exact hm (Nat.zero_le k)
  have hi (k : ℕ) : IntervalIntegrable (radialDensity ell τ fg) volume
      (grid k : ℝ) (grid (k+1) : ℝ) :=
    sample_interval (ell := ell) (τ := τ) fg (hs k) (hm (Nat.le_succ k))
  calc
    _ = _ := comparisonMatrix_assembled ell τ h0
    _ ≤ ∑ k ∈ range 768, ∫ r in (grid k : ℝ)..(grid (k+1) : ℝ), radialDensity ell τ fg r := by
      apply sum_le_sum
      intro k hk
      have hab := hm (Nat.le_succ k)
      apply cell_matrix_le (h ⟨k, mem_range.mp hk⟩) (hf.mono (fun _ hr => (hs k).trans hr.1))
        (derivative_integrable (hs k) hab hg)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
          (memLp_interval (hs k) hab hg).integrable_sq)
      intro x hx y hy
      by_cases hxy : x ≤ y
      · exact hFTC x y ((hs k).trans hx.1) hxy
      · rw [intervalIntegral.integral_symm, hFTC y x ((hs k).trans hy.1) (le_of_not_ge hxy)]
        ring
    _ = ∫ r in innerRadius..5, radialDensity ell τ fg r := by
      rw [sum_integral_adjacent_intervals (fun k _ => hi k), grid_start, grid_end]
    _ ≤ radialEnergy ell τ fg := by
      have hh : innerRadius ≤ (5 : ℝ) := by norm_num [innerRadius]
      have hD := radialDensity_integrable ell τ fg
      have hT : IntegrableOn (radialDensity ell τ fg) (Ioi (5 : ℝ)) :=
        hD.mono_set (Ioi_subset_Ioi hh)
      have hT0 : 0 ≤ ∫ r in Ioi (5 : ℝ), radialDensity ell τ fg r := by
        apply setIntegral_nonneg measurableSet_Ioi
        intro r hr
        have hG := tail_gap ell (show 5 ≤ r from (mem_Ioi.mp hr).le) hτ
        unfold radialDensity
        exact add_nonneg (by positivity) (mul_nonneg (by linarith) (sq_nonneg _))
      unfold radialEnergy
      rw [← integral_interval_add_Ioi hD hT]
      exact le_add_of_nonneg_right hT0

end
end W4Ionization.SecondPeriod.FluorineExterior
