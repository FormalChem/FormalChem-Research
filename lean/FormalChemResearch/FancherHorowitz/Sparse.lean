module

public import FormalChemResearch.FancherHorowitz.BinaryCuts

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Matrix Chemlib.Foundations.MatrixTree
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype E]

def support (q : E → ℝ) := univ.filter fun e => 0 < q e

def obs (v : V → ℝ) (z : E → ℝ) (b : V → ℝ) :=
  z ⬝ᵥ (fun e => dropAcross G v e * b (G.tail e))

def NullFlow (v : V → ℝ) (z : E → ℝ) : Prop :=
  (∀ b, z ⬝ᵥ dropAcross G b = 0) ∧ ∀ b, obs G v z b = 0

def Independent (v : V → ℝ) (q : E → ℝ) : Prop :=
  ∀ z, (∀ e, e ∉ support q → z e = 0) → NullFlow G v z → z = 0

private theorem positive_null {v : V → ℝ} {z : E → ℝ} (hz : NullFlow G v z)
    (hp : ∀ e, 0 ≤ z e) (d : E → ℝ) :
    z ⬝ᵥ (fun e => dropAcross G v e * d e) = 0 := by
  have eq : ∑ e, z e * (dropAcross G v e)^2 = 0 := by
    calc
      _ = 2 * obs G v z v - z ⬝ᵥ dropAcross G (fun i => v i ^ 2) := by
        simp only [obs, dotProduct, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro e _
        unfold dropAcross
        ring
      _ = 0 := by rw [hz.1, hz.2]; ring
  apply sum_eq_zero
  intro e he
  have he' := (sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hp i) (sq_nonneg (dropAcross G v i)))).mp eq e he
  rcases mul_eq_zero.mp he' with h | h
  · rw [h, zero_mul]
  simp [sq_eq_zero_iff.mp h, zero_mul, mul_zero]

private theorem direction (v : V → ℝ) (d q : E → ℝ) (h : ¬ Independent G v q) :
    ∃ z, (∀ e, e ∉ support q → z e = 0) ∧ NullFlow G v z ∧
      (∃ e, 0 < z e) ∧ 0 ≤ z ⬝ᵥ (fun e => dropAcross G v e * d e) := by
  unfold Independent at h
  push Not at h
  obtain ⟨z, hs, hz, hn⟩ := h
  have neg : NullFlow G v (-z) := ⟨fun b => by rw [neg_dotProduct, hz.1, neg_zero],
    fun b => by unfold obs; rw [neg_dotProduct, neg_eq_zero]; exact hz.2 b⟩
  have ns : ∀ e, e ∉ support q → (-z) e = 0 := fun e he => by simp [hs e he]
  by_cases hp : ∃ e, 0 < z e
  · by_cases hh : 0 ≤ z ⬝ᵥ (fun e => dropAcross G v e * d e)
    · exact ⟨z, hs, hz, hp, hh⟩
    refine ⟨-z, ns, neg, ?_, by rw [neg_dotProduct]; exact neg_nonneg.mpr (le_of_not_ge hh)⟩
    by_contra! he
    exact hh (positive_null G hz (fun e => neg_nonpos.mp (he e)) d).ge
  push Not at hp
  have he : ∀ e, 0 ≤ (-z) e := fun e => neg_nonneg.mpr (hp e)
  refine ⟨-z, ns, neg, ?_, (positive_null G neg he d).ge⟩
  by_contra! hh
  exact hn (neg_eq_zero.mp (funext fun e => le_antisymm (hh e) (he e)))

theorem descent (v : V → ℝ) (d q : E → ℝ) (hq : Circulation G q) :
    ∃ p, Circulation G p ∧ support p ⊆ support q ∧ Independent G v p ∧
      (∀ b, obs G v p b = obs G v q b) ∧
      ∀ g, p ⬝ᵥ gap G v d g ≤ q ⬝ᵥ gap G v d g := by
  by_cases h : Independent G v q
  · exact ⟨q, hq, Subset.refl _, h, fun _ => rfl, fun _ => le_rfl⟩
  obtain ⟨z, hs, hz, ⟨i, hi⟩, hn⟩ := direction G v d q h
  obtain ⟨e, he, hm⟩ := exists_min_image (support z) (fun a => q a / z a)
    ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hz' (a : E) (ha : 0 < z a) : a ∈ support q := by
    by_contra h'
    exact ha.ne' (hs a h')
  have he' := (mem_filter.mp he).2
  let t := q e / z e
  have ht : 0 < t := div_pos (mem_filter.mp (hz' e he')).2 he'
  let p := q - t • z
  have hp : Circulation G p := by
    constructor
    · intro a
      apply sub_nonneg.mpr
      by_cases ha : 0 < z a
      · exact (le_div_iff₀ ha).mp (hm a (mem_filter.mpr ⟨mem_univ _, ha⟩))
      exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt ha)).trans (hq.1 a)
    · intro b
      simp [p, sub_dotProduct, smul_dotProduct, hq.2, hz.1]
  have sub : support p ⊂ support q := by
    constructor
    · intro a ha
      by_contra h'
      have hx : 0 < p a := (mem_filter.mp ha).2
      simp [p, hs a h'] at hx
      exact h' (mem_filter.mpr ⟨mem_univ _, hx⟩)
    · intro h'
      have hx : 0 < p e := (mem_filter.mp (h' (hz' e he'))).2
      simp [p, t, div_mul_cancel₀ _ he'.ne'] at hx
  obtain ⟨r, hr, hsub, hind, ho, hg⟩ := descent v d p hp
  refine ⟨r, hr, hsub.trans sub.1, hind, fun b => (ho b).trans ?_, fun g => (hg g).trans ?_⟩
  · unfold obs
    rw [show p = q - t • z from rfl, sub_dotProduct, smul_dotProduct, (show z ⬝ᵥ (fun e => dropAcross G v e * b (G.tail e)) = 0 from hz.2 b), smul_zero, sub_zero]
  · have eq : z ⬝ᵥ gap G v d g = obs G v z g + z ⬝ᵥ (fun e => dropAcross G v e * d e) := by
      simp [gap, obs, dotProduct, mul_add, sum_add_distrib]
    unfold p
    rw [sub_dotProduct, smul_dotProduct, eq, hz.2, zero_add]
    exact sub_le_self _ (mul_nonneg ht.le hn)
termination_by (support q).card
decreasing_by exact card_lt_card sub

end FormalChemResearch.FancherHorowitz
