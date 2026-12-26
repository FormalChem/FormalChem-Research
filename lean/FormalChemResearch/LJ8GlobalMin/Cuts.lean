module

public import FormalChemResearch.LJ8GlobalMin.Model
public import FormalChemResearch.LJ8GlobalMin.PairBounds
public import FormalChemResearch.LJ8GlobalMin.Forces
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Soundness of the relaxation cuts

This module proves the algebraic soundness statements used by every numerical
certificate layer:

* LP duality and the Farkas infeasibility form;
* the traceless-tensor (second-moment) PSD cut;
* the centred-Gram PSD cut and the rank-three distance moment inequality;
* weak-edge counting and vertex-deletion lower bounds.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open FormalChemResearch.Common

namespace FormalChemResearch.LJ8GlobalMin

variable {N : ℕ}

/-! ### Linear-programming duality and Farkas certificates -/

/-- Soundness of a box-constrained rational dual certificate. -/
theorem lp_dual_certificate_sound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : κ → ι → ℝ) (b : κ → ℝ) (ℓ u c : ι → ℝ) (μ : κ → ℝ) (z : ι → ℝ)
    (hμ : ∀ k, 0 ≤ μ k) (hM : ∀ k, (∑ i, M k i * z i) ≤ b k)
    (hbox : ∀ i, ℓ i ≤ z i ∧ z i ≤ u i) :
    -(∑ k, μ k * b k) +
      (∑ i, min ((c i + ∑ k, μ k * M k i) * ℓ i)
        ((c i + ∑ k, μ k * M k i) * u i)) ≤ ∑ i, c i * z i := by
  let ξ (i : ι) : ℝ := c i + ∑ k, μ k * M k i
  have hmin (i : ι) : min (ξ i * ℓ i) (ξ i * u i) ≤ ξ i * z i := by
    rcases le_total 0 (ξ i) with hp | hn
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hbox i).1 hp)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hbox i).2 hn)
  have hconstraints : (∑ k, μ k * (∑ i, M k i * z i)) ≤ ∑ k, μ k * b k :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM k) (hμ k)
  have hexpand : (∑ i, ξ i * z i) =
      (∑ i, c i * z i) + ∑ k, μ k * (∑ i, M k i * z i) := by
    simp only [ξ, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset κ))]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmin i)
  rw [hexpand] at hsum
  change -(∑ k, μ k * b k) + (∑ i, min (ξ i * ℓ i) (ξ i * u i)) ≤ _
  linarith

/-- A Farkas certificate of positive dual bound on a zero objective is infeasible. -/
theorem farkas_certificate_sound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : κ → ι → ℝ) (b : κ → ℝ) (ℓ u : ι → ℝ) (μ : κ → ℝ) (z : ι → ℝ)
    (hμ : ∀ k, 0 ≤ μ k) (hM : ∀ k, (∑ i, M k i * z i) ≤ b k)
    (hbox : ∀ i, ℓ i ≤ z i ∧ z i ≤ u i)
    (hpos : 0 < -(∑ k, μ k * b k) +
      (∑ i, min ((∑ k, μ k * M k i) * ℓ i) ((∑ k, μ k * M k i) * u i))) : False := by
  have h := lp_dual_certificate_sound M b ℓ u (fun _ => 0) μ z hμ hM hbox
  simp only [zero_mul, zero_add, Finset.sum_const_zero] at h
  linarith

/-! ### Weak-edge counting -/

theorem unordered_pairs_card (N : ℕ) : (unorderedPairs N).card = N.choose 2 := by
  simpa only [unorderedPairs, Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin] using
    Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin N)))

private theorem unordered_pairs_card_real (N : ℕ) :
    ((unorderedPairs N).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  rw [unordered_pairs_card]
  exact Nat.cast_choose_two ℝ N

private theorem sum_ge_weak_count {α : Type*} (T : Finset α) (f : α → ℝ) (τ : ℝ)
    (hτ : τ < 1) (hfloor : ∀ p ∈ T, -1 ≤ f p) (m : ℕ)
    (hm : m ≤ (T.filter fun p => -τ ≤ f p).card) :
    -(T.card : ℝ) + (m : ℝ) * (1 - τ) ≤ ∑ p ∈ T, f p := by
  let W := T.filter fun p => -τ ≤ f p
  let R := T.filter fun p => ¬ -τ ≤ f p
  have hweak : -(W.card : ℝ) * τ ≤ ∑ p ∈ W, f p := by
    have h := Finset.sum_le_sum (s := W) (f := fun _ => -τ)
      (fun p hp => (Finset.mem_filter.mp hp).2)
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_neg, neg_mul] using h
  have hrest : -(R.card : ℝ) ≤ ∑ p ∈ R, f p := by
    have h := Finset.sum_le_sum (s := R) (f := fun _ => (-1 : ℝ))
      (fun p hp => hfloor p (Finset.mem_filter.mp hp).1)
    simpa using h
  have hcard : (W.card : ℝ) + (R.card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := T) (p := fun p => -τ ≤ f p)
  have hsum : (∑ p ∈ W, f p) + (∑ p ∈ R, f p) = ∑ p ∈ T, f p :=
    Finset.sum_filter_add_sum_filter_not T (fun p => -τ ≤ f p) f
  have hmono : (m : ℝ) * (1 - τ) ≤ (W.card : ℝ) * (1 - τ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (sub_nonneg.mpr hτ.le)
  linarith only [hweak, hrest, hcard, hsum, hmono]

/-- Pairs with pair energy at least `-τ`. -/
def weakPairs (X : Config 3 N) (τ : ℝ) : Finset (Fin N × Fin N) :=
  (unorderedPairs N).filter fun p => -τ ≤ ljPair (sqDist X p.1 p.2)

theorem energy_ge_weak_edge_count (X : Config 3 N) (_hX : CollisionFree X) (τ : ℝ)
    (hτ : τ < 1) (m : ℕ) (hm : m ≤ (weakPairs X τ).card) :
    -((N : ℝ) * ((N : ℝ) - 1) / 2) + (m : ℝ) * (1 - τ) ≤ energy N X := by
  rw [energy_eq_sum_unordered, ← unordered_pairs_card_real N]
  refine sum_ge_weak_count (unorderedPairs N) (fun p => ljPair (sqDist X p.1 p.2)) τ hτ ?_ m ?_
  · intro p hp
    exact ljPair_ge_neg_one _
  · exact hm

theorem weak_edge_count_le (X : Config 3 N) (_hX : CollisionFree X) (τ U : ℝ)
    (hτ : τ < 1) (m : ℕ) (hm : m ≤ (weakPairs X τ).card) (hU : energy N X ≤ U) :
    (m : ℝ) * (1 - τ) ≤ (N : ℝ) * ((N : ℝ) - 1) / 2 + U := by
  linarith only [(energy_ge_weak_edge_count X _hX τ hτ m hm).trans hU]

/-- Vertex-deletion lower bound, expressed with our `incidentPairs`. -/
theorem weak_incident_count_lower_bound (X : Config 3 N)
    (S : Finset (Fin N)) (τ L : ℝ) (hτ : τ < 1) (hL : L ≤ inducedEnergy X S)
    (m : ℕ) (hm : m ≤ ((incidentPairs S).filter fun p =>
      -τ ≤ ljPair (sqDist X p.1 p.2)).card) :
    L - (((incidentPairs S).card - m : ℕ) : ℝ) - τ * (m : ℝ) ≤ energy N X := by
  have hsubset : incidentPairs S ⊆ unorderedPairs N := Finset.filter_subset _ _
  have hincident := sum_ge_weak_count (incidentPairs S) (fun p => ljPair (sqDist X p.1 p.2))
    τ hτ (fun p _ => ljPair_ge_neg_one _) m hm
  have hm' : m ≤ (incidentPairs S).card := hm.trans (Finset.card_filter_le _ _)
  have hsum : inducedEnergy X S + (∑ p ∈ incidentPairs S, ljPair (sqDist X p.1 p.2)) =
      energy N X := by
    rw [energy_eq_sum_unordered]
    change (∑ p ∈ inducedPairs S, ljPair (sqDist X p.1 p.2)) +
      (∑ p ∈ incidentPairs S, ljPair (sqDist X p.1 p.2)) =
      ∑ p ∈ unorderedPairs N, ljPair (sqDist X p.1 p.2)
    unfold inducedPairs incidentPairs
    exact Finset.sum_filter_add_sum_filter_not (unorderedPairs N)
      (fun p => p.1 ∈ S ∧ p.2 ∈ S) (fun p => ljPair (sqDist X p.1 p.2))
  rw [Nat.cast_sub hm']
  linarith only [hL, hincident, hsum]

/-! ### Traceless-tensor PSD cut -/

/-- An unordered edge of the complete graph on `N` particles. -/
abbrev Edge8 := {p : Fin 8 × Fin 8 // p.1 < p.2}

/-- Edge displacement vector. -/
def edgeVec8 (X : Config 3 8) (e : Edge8) : Fin 3 → ℝ :=
  fun a => X e.val.1 a - X e.val.2 a

/-- Edge squared length. -/
def edgeSqDist8 (X : Config 3 8) (e : Edge8) : ℝ := sqDist X e.val.1 e.val.2

/-- Traceless second-moment tensor of an edge. -/
def tracelessTensor8 (X : Config 3 8) (e : Edge8) (a b : Fin 3) : ℝ :=
  edgeVec8 X e a * edgeVec8 X e b - (if a = b then edgeSqDist8 X e / 3 else 0)

theorem edge_inner_eq_sqDist8 (X : Config 3 8) (e f : Edge8) :
    coordDot (edgeVec8 X e) (edgeVec8 X f) =
      (sqDist X e.val.1 f.val.2 + sqDist X e.val.2 f.val.1 -
        sqDist X e.val.1 f.val.1 - sqDist X e.val.2 f.val.2) / 2 := by
  simp only [coordDot, edgeVec8, sqDist, dotProduct, Pi.sub_apply, Fin.sum_univ_three]
  ring

private theorem tensor_contraction8 (X : Config 3 8) (e f : Edge8) :
    (∑ a : Fin 3, ∑ b : Fin 3, tracelessTensor8 X e a b * tracelessTensor8 X f a b) =
      coordDot (edgeVec8 X e) (edgeVec8 X f) ^ 2 - edgeSqDist8 X e * edgeSqDist8 X f / 3 := by
  simp only [tracelessTensor8, edgeSqDist8, sqDist, dotProduct, coordDot, edgeVec8,
    Fin.sum_univ_three]
  norm_num
  ring

private theorem weighted_gram_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (w : ι → ℝ) :
    (∑ i, ∑ j, w i * w j * (∑ a, v i a * v j a)) =
      ∑ a, (∑ i, w i * v i a) ^ 2 := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, ∑ a, (w i * v i a) * (w j * v j a) := by
      congr 1
      funext i
      congr 1
      funext j
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      conv_lhs =>
        enter [2, i]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

theorem traceless_tensor_gram_psd8 (X : Config 3 8) (α : Edge8 → ℝ) :
    0 ≤ ∑ e, ∑ f, α e * α f *
      (coordDot (edgeVec8 X e) (edgeVec8 X f) ^ 2 - edgeSqDist8 X e * edgeSqDist8 X f / 3) := by
  have h := weighted_gram_eq (fun e (ab : Fin 3 × Fin 3) => tracelessTensor8 X e ab.1 ab.2) α
  have hnonneg : 0 ≤ ∑ ab : Fin 3 × Fin 3,
      (∑ e, α e * tracelessTensor8 X e ab.1 ab.2) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← h] at hnonneg
  have hstep (i j : Edge8) :
      (∑ a : Fin 3 × Fin 3, tracelessTensor8 X i a.1 a.2 *
          tracelessTensor8 X j a.1 a.2) =
        coordDot (edgeVec8 X i) (edgeVec8 X j) ^ 2 -
          edgeSqDist8 X i * edgeSqDist8 X j / 3 := by
    rw [Fintype.sum_prod_type]
    exact tensor_contraction8 X i j
  simpa only [hstep] using hnonneg

/-! ### Centred Gram PSD cut and the rank-three moment inequality -/

/-- Centred coordinate of particle `i`. -/
def centeredCoord (X : Config 3 N) (i : Fin N) (a : Fin 3) : ℝ :=
  X i a - (∑ j, X j a) / N

/-- Centred Gram matrix entries. -/
def centeredGram (X : Config 3 N) (i j : Fin N) : ℝ :=
  coordDot (centeredCoord X i) (centeredCoord X j)

theorem centered_gram_psd (X : Config 3 N) (u : Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j, u i * u j * centeredGram X i j := by
  unfold centeredGram coordDot
  rw [weighted_gram_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem centered_gram_sqDist (X : Config 3 N) (i j : Fin N) :
    sqDist X i j = centeredGram X i i + centeredGram X j j - 2 * centeredGram X i j := by
  simp only [centeredGram, coordDot, sqDist, dotProduct, Pi.sub_apply, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  unfold centeredCoord
  ring

private theorem sum_centered (X : Config 3 N) (hN : 0 < N) (a : Fin 3) :
    ∑ i, centeredCoord X i a = 0 := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [centeredCoord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem centered_gram_row_sum (X : Config 3 N) (hN : 0 < N) (i : Fin N) :
    ∑ j, centeredGram X i j = 0 := by
  simp only [centeredGram, coordDot]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, sum_centered X hN]

private theorem centered_gram_symm (X : Config 3 N) (i j : Fin N) :
    centeredGram X i j = centeredGram X j i := by
  simp [centeredGram, coordDot, mul_comm]

private theorem two_mul_sum_unordered' {F : Fin N → Fin N → ℝ}
    (hsymm : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) :
    2 * (∑ p ∈ unorderedPairs N, F p.1 p.2) = ∑ i, ∑ j, F i j := by
  classical
  rw [unorderedPairs, Finset.sum_filter, ← Fintype.sum_prod_type' F]
  let lower (p : Fin N × Fin N) := if p.1 < p.2 then F p.1 p.2 else 0
  have hpoint (p : Fin N × Fin N) : F p.1 p.2 = lower p + lower p.swap := by
    obtain ⟨i, j⟩ := p
    rcases lt_trichotomy i j with h | rfl | h
    · simp [lower, h, not_lt_of_gt h]
    · simp [lower, hdiag]
    · simp [lower, h, not_lt_of_gt h, hsymm j i]
  change 2 * (∑ p, lower p) = _
  rw [show (∑ p : Fin N × Fin N, F p.1 p.2) = ∑ p, (lower p + lower p.swap) from
    Finset.sum_congr rfl fun p _ => hpoint p]
  rw [Finset.sum_add_distrib, show (∑ p : Fin N × Fin N, lower p.swap) = ∑ p, lower p from
    Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) lower]
  ring

private theorem finite_cauchy_schwarz {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) f

private def covariance (X : Config 3 N) (a b : Fin 3) : ℝ :=
  ∑ i, centeredCoord X i a * centeredCoord X i b

private theorem gram_squares_eq_covariance_squares (X : Config 3 N) :
    (∑ i, ∑ j, centeredGram X i j ^ 2) = ∑ a, ∑ b, covariance X a b ^ 2 := by
  simp only [centeredGram, coordDot, covariance, pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, ∑ a, ∑ b,
        (centeredCoord X i a * centeredCoord X i b) *
          (centeredCoord X j a * centeredCoord X j b) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by
      conv_lhs =>
        enter [2, i]
        rw [Finset.sum_comm]
        enter [2, a]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        enter [2, a]
        rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm

private theorem centered_gram_trace_sq_le (X : Config 3 N) :
    (∑ i, centeredGram X i i) ^ 2 ≤ 3 * ∑ i, ∑ j, centeredGram X i j ^ 2 := by
  rw [gram_squares_eq_covariance_squares]
  have htrace : ∑ i, centeredGram X i i = ∑ a, covariance X a a := by
    unfold centeredGram coordDot covariance
    rw [Finset.sum_comm]
  have hdiag : (∑ a, covariance X a a ^ 2) ≤ ∑ a, ∑ b, covariance X a b ^ 2 :=
    Finset.sum_le_sum fun a _ => Finset.single_le_sum
      (f := fun b => covariance X a b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  rw [htrace]
  have hcs := finite_cauchy_schwarz fun a => covariance X a a
  norm_num at hcs
  linarith

private theorem sum_sqDist_eq (X : Config 3 N) (hN : 0 < N) :
    (∑ p ∈ unorderedPairs N, sqDist X p.1 p.2) = N * ∑ i, centeredGram X i i := by
  have h := two_mul_sum_unordered'
    (F := sqDist X) (sqDist_comm X) (fun i => by simp [sqDist, dotProduct])
  conv at h =>
    rhs
    simp only [centered_gram_sqDist, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      centered_gram_row_sum X hN, mul_zero, Finset.sum_const_zero, sub_zero]
  linarith

private theorem sum_sqDist_sq_eq (X : Config 3 N) (hN : 0 < N) :
    (∑ p ∈ unorderedPairs N, sqDist X p.1 p.2 ^ 2) =
      2 * (∑ i, ∑ j, centeredGram X i j ^ 2) +
        N * (∑ i, centeredGram X i i ^ 2) + (∑ i, centeredGram X i i) ^ 2 := by
  have h := two_mul_sum_unordered'
    (F := fun i j => sqDist X i j ^ 2)
    (fun i j => by rw [sqDist_comm X i j])
    (fun i => by simp [sqDist, dotProduct])
  let g := centeredGram X
  have hrow (i : Fin N) : ∑ j, g i j = 0 := centered_gram_row_sum X hN i
  have hcol (j : Fin N) : ∑ i, g i j = 0 := by
    simp only [show ∀ i, g i j = g j i from fun i => centered_gram_symm X i j]
    exact hrow j
  have hcross : (∑ i, ∑ j, g j j * g i j) = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hcol]
  have hpoly (i j : Fin N) :
      sqDist X i j ^ 2 =
        g i i ^ 2 + g j j ^ 2 + 4 * g i j ^ 2 + 2 * (g i i * g j j) -
          4 * (g i i * g i j) - 4 * (g j j * g i j) := by
    rw [centered_gram_sqDist]
    change (g i i + g j j - 2 * g i j) ^ 2 = _
    ring
  conv at h =>
    rhs
    simp only [hpoly, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, hrow, mul_zero, Finset.sum_const_zero,
      sub_zero, hcross]
  rw [pow_two]
  change _ = 2 * (∑ i, ∑ j, g i j ^ 2) + N * (∑ i, g i i ^ 2) + _
  linarith

/-- The rank-three distance moment inequality for `N` particles in `ℝ³`. -/
theorem rank3_distance_moment_ineq (X : Config 3 N) (hN : 0 < N) :
    8 * (∑ p ∈ unorderedPairs N, sqDist X p.1 p.2) ^ 2 ≤
      3 * (N : ℝ) ^ 2 * (∑ p ∈ unorderedPairs N, sqDist X p.1 p.2 ^ 2) := by
  rw [sum_sqDist_eq X hN, sum_sqDist_sq_eq X hN]
  have htrace := centered_gram_trace_sq_le X
  have hdiag := finite_cauchy_schwarz fun i => centeredGram X i i
  simp only [Fintype.card_fin] at hdiag
  have hmoment : 8 * (∑ i, centeredGram X i i) ^ 2 ≤
      3 * (2 * (∑ i, ∑ j, centeredGram X i j ^ 2) +
        N * (∑ i, centeredGram X i i ^ 2) + (∑ i, centeredGram X i i) ^ 2) := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hmoment (sq_nonneg (N : ℝ))]

theorem rank3_distance_moment_ineq_eight (X : Config 3 8) :
    (∑ p ∈ unorderedPairs 8, sqDist X p.1 p.2) ^ 2 ≤
      24 * (∑ p ∈ unorderedPairs 8, sqDist X p.1 p.2 ^ 2) := by
  have h := rank3_distance_moment_ineq X (by decide)
  norm_num at h
  linarith

theorem rank3_distance_moment_ineq_seven (X : Config 3 7) :
    8 * (∑ p ∈ unorderedPairs 7, sqDist X p.1 p.2) ^ 2 ≤
      147 * (∑ p ∈ unorderedPairs 7, sqDist X p.1 p.2 ^ 2) := by
  simpa only [Nat.cast_ofNat, show (3 : ℝ) * 7 ^ 2 = 147 by norm_num] using
    rank3_distance_moment_ineq X (by decide)

/-! ### Pair-indexed invariants used by the certification layer -/

theorem sqDist_eq_zero_of_self {N : ℕ} (X : Config 3 N) (i : Fin N) : sqDist X i i = 0 := by
  simp [sqDist, dotProduct]

/-- Pairs with energy at least `-τ` in the `inducedPairs`/`incidentPairs` vocabulary. -/
theorem incident_pairs_card {N : ℕ} (S : Finset (Fin N)) :
    (incidentPairs S).card = N.choose 2 - S.card.choose 2 := by
  classical
  have hret : (inducedPairs S).card = S.card.choose 2 := by
    have h : inducedPairs S = (S ×ˢ S).filter fun p : Fin N × Fin N => p.1 < p.2 := by
      ext p
      simp [inducedPairs, unorderedPairs, and_comm]
    rw [h, Finset.card_product_filter_lt]
  have h : (inducedPairs S).card + (incidentPairs S).card = (unorderedPairs N).card :=
    Finset.card_filter_add_card_filter_not (s := unorderedPairs N)
      (p := fun p => p.1 ∈ S ∧ p.2 ∈ S)
  rw [hret, unordered_pairs_card] at h
  omega

end FormalChemResearch.LJ8GlobalMin
