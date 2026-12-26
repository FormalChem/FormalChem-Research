module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.GeneralSoundnessKernel.Part1

@[expose] public section




set_option synthInstance.maxSize 100000

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Soundness of finite-dimensional distance, certificate, and energy bounds. -/

open scoped BigOperators

namespace GeneralSoundnessKernel

noncomputable section

variable {d N : ℕ}
section DualCertificates
variable {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]

theorem farkas_infeasibility_sound_of_zero_residual
    (A : κ → ι → ℝ) (b : κ → ℝ) (P : γ → AffineCone ι) (μ : κ → ℝ) (width : γ → ℕ)
    (v : (r : γ) → Fin (width r) → Fin (P r).size → ℝ) (hμ : ∀ k, 0 ≤ μ k)
    (hres : ∀ i, (∑ k, μ k * A k i) = ∑ r, ∑ f, quadraticForm ((P r).coeff i) (v r f))
    (hdual : 0 < -(∑ k, μ k * b k) - (∑ r, ∑ f, quadraticForm (P r).offset (v r f))) :
    ¬ ∃ z : ι → ℝ, (∀ k, (∑ i, A k i * z i) ≤ b k) ∧
      (∀ r w, 0 ≤ quadraticForm ((P r).eval z) w) := by
  rintro ⟨z, hA, hP⟩
  have h := lp_sdp_dual_certificate_sound_of_zero_residual A b P (fun _ => 0) μ width v z hμ hA hP
    (fun i => by simp only [zero_add, hres i, sub_self])
  simp only [zero_mul, Finset.sum_const_zero] at h
  exact (not_lt_of_ge h) hdual

end DualCertificates

section Energy

def pairEnergy (V : ℝ → ℝ) (X : Config d N) (p : Fin N × Fin N) : ℝ :=
  V (Real.sqrt (sqDist X p.1 p.2))

def energy (V : ℝ → ℝ) (X : Config d N) : ℝ :=
  ∑ p ∈ unorderedPairs N, pairEnergy V X p

def weakPairs (V : ℝ → ℝ) (X : Config d N) (τ : ℝ) : Finset (Fin N × Fin N) :=
  (unorderedPairs N).filter fun p => -τ ≤ pairEnergy V X p

theorem unordered_pairs_card (N : ℕ) : (unorderedPairs N).card = N.choose 2 := by
  simpa only [unorderedPairs, Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin] using
    Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin N)))

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_unordered_pairs_card_real (N : ℕ) :
    ((unorderedPairs N).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  rw [unordered_pairs_card]
  exact Nat.cast_choose_two ℝ N

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sum_ge_weak_count {α : Type*} (T : Finset α) (f : α → ℝ) (τ : ℝ)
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

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_pairEnergy_ge_neg_one (V : ℝ → ℝ) (X : Config d N)
    (hV : ∀ r > 0, -1 ≤ V r) (hX : CollisionFree X)
    (p : Fin N × Fin N) (hp : p ∈ unorderedPairs N) : -1 ≤ pairEnergy V X p :=
  hV _ (Real.sqrt_pos_of_pos (hX _ _ (ne_of_lt (Finset.mem_filter.mp hp).2)))

theorem energy_ge_weak_edge_count (V : ℝ → ℝ) (X : Config d N) (τ : ℝ)
    (hV : ∀ r > 0, -1 ≤ V r) (hX : CollisionFree X) (hτ : τ < 1)
    (m : ℕ) (hm : m ≤ (weakPairs V X τ).card) :
    -((N : ℝ) * ((N : ℝ) - 1) / 2) + (m : ℝ) * (1 - τ) ≤ energy V X := by
  rw [← _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_unordered_pairs_card_real N]
  exact _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sum_ge_weak_count _ _ τ hτ (_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_pairEnergy_ge_neg_one V X hV hX) m hm

theorem weak_edge_count_le (V : ℝ → ℝ) (X : Config d N) (τ U : ℝ)
    (hV : ∀ r > 0, -1 ≤ V r) (hX : CollisionFree X) (hτ : τ < 1)
    (m : ℕ) (hm : m ≤ (weakPairs V X τ).card) (hU : energy V X ≤ U) :
    (m : ℝ) * (1 - τ) ≤ (N : ℝ) * ((N : ℝ) - 1) / 2 + U := by
  linarith only [(energy_ge_weak_edge_count V X τ hV hX hτ m hm).trans hU]

/-- Pairs whose two endpoints survive deletion of `S`. -/
def retainedPairs (S : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (unorderedPairs N).filter fun p => p.1 ∉ S ∧ p.2 ∉ S

/-- Pairs with at least one endpoint in the deleted set `S`. -/
def incidentPairs (S : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (unorderedPairs N).filter fun p => ¬ (p.1 ∉ S ∧ p.2 ∉ S)

def retainedEnergy (V : ℝ → ℝ) (X : Config d N) (S : Finset (Fin N)) : ℝ :=
  ∑ p ∈ retainedPairs S, pairEnergy V X p

def weakIncidentPairs (V : ℝ → ℝ) (X : Config d N) (S : Finset (Fin N)) (τ : ℝ) :
    Finset (Fin N × Fin N) :=
  (incidentPairs S).filter fun p => -τ ≤ pairEnergy V X p

theorem retained_pairs_card (S : Finset (Fin N)) :
    (retainedPairs S).card = (N - S.card).choose 2 := by
  classical
  have h : retainedPairs S = (Sᶜ ×ˢ Sᶜ).filter fun p => p.1 < p.2 := by
    ext p
    simp [retainedPairs, unorderedPairs, and_comm]
  rw [h, Finset.card_product_filter_lt]
  simp [Finset.card_compl]

theorem incident_pairs_card (S : Finset (Fin N)) :
    (incidentPairs S).card = N.choose 2 - (N - S.card).choose 2 := by
  have h : (retainedPairs S).card + (incidentPairs S).card = (unorderedPairs N).card :=
    Finset.card_filter_add_card_filter_not (s := unorderedPairs N)
      (p := fun p => p.1 ∉ S ∧ p.2 ∉ S)
  rw [retained_pairs_card, unordered_pairs_card] at h
  omega

theorem vertex_deletion_energy_lower_bound (V : ℝ → ℝ) (X : Config d N)
    (S : Finset (Fin N)) (τ L : ℝ) (hV : ∀ r > 0, -1 ≤ V r)
    (hX : CollisionFree X) (hτ : τ < 1) (hL : L ≤ retainedEnergy V X S)
    (m : ℕ) (hm : m ≤ (weakIncidentPairs V X S τ).card) :
    L - (((incidentPairs S).card - m : ℕ) : ℝ) - τ * (m : ℝ) ≤ energy V X := by
  have hsubset : incidentPairs S ⊆ unorderedPairs N := Finset.filter_subset _ _
  have hincident := _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sum_ge_weak_count (incidentPairs S) (pairEnergy V X) τ hτ
    (fun p hp => _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_pairEnergy_ge_neg_one V X hV hX p (hsubset hp)) m hm
  have hm' : m ≤ (incidentPairs S).card := hm.trans (Finset.card_filter_le _ _)
  have hsum : retainedEnergy V X S + (∑ p ∈ incidentPairs S, pairEnergy V X p) =
      energy V X :=
    Finset.sum_filter_add_sum_filter_not (unorderedPairs N)
      (fun p => p.1 ∉ S ∧ p.2 ∉ S) (pairEnergy V X)
  rw [Nat.cast_sub hm']
  linarith only [hL, hincident, hsum]

end Energy

end

end GeneralSoundnessKernel
