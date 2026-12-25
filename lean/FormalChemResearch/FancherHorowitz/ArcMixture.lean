module

public import FormalChemResearch.FancherHorowitz.Hierarchy

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Matrix Chemlib.Foundations.MatrixTree
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype E] [Fintype V]

def residual (q : E → ℝ) (v : V → ℝ) (F : Family G) (e : E) :=
  obs G v q (fun a => incidence F.val a e) + q e * dropAcross G v e

def ArcMixture (q : E → ℝ) (v : V → ℝ) :=
  ∃ θ : Family G → ℝ, (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 ∧
    ∀ e, ∑ i, θ i * residual G q v i e = 0

theorem residual_pair (q d : E → ℝ) (v : V → ℝ) (F : Family G) :
    residual G q v F ⬝ᵥ d = energy G q v d F.val := by
  simp only [residual, obs, dotProduct, add_mul, sum_mul, sum_add_distrib]
  rw [sum_comm]
  unfold energy
  rw [dotProduct, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp [gap, factors, cost, incidence, mul_add, ite_mul, mul_ite, mul_sum, mul_assoc]

/-- Split an unrestricted datum into two nonnegative coordinates per edge.
On a one-vertex auxiliary graph Kirchhoff imposes no further constraints. -/
private theorem signed_minimax {I : Type} [Fintype I] (R : I → E → ℝ) :
    (∀ d : E → ℝ, ∃ i, 0 ≤ R i ⬝ᵥ d) ↔
      ∃ θ : I → ℝ, (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 ∧ ∀ e, ∑ i, θ i * R i e = 0 := by
  let H : Graph Unit (E ⊕ E) := ⟨fun _ => (), fun _ => ()⟩
  have hs : Strong H := fun a b => ⟨0, fun _ => le_rfl, fun v => by simp [Subsingleton.elim a b]⟩
  let c (i : I) : E ⊕ E → ℝ := Sum.elim (R i) (-R i)
  have he (p : E ⊕ E → ℝ) (i : I) :
      p ⬝ᵥ c i = R i ⬝ᵥ fun e => p (.inl e) - p (.inr e) := by
    rw [dotProduct, Fintype.sum_sum_type, dotProduct]
    simp [c, mul_add, sum_add_distrib, mul_comm, sub_eq_add_neg]
  constructor
  · intro h
    have ha : Adaptive H c := by
      intro p _
      obtain ⟨i, hi⟩ := h (fun e => p (.inl e) - p (.inr e))
      exact ⟨i, (he p i).symm ▸ hi⟩
    obtain ⟨θ, hp, hn, φ, hφ⟩ := (reverse_minimax H hs c).mp ha
    refine ⟨θ, hp, hn, fun e => le_antisymm ?_ ?_⟩
    · simpa [H, dropAcross, c] using hφ (.inr e)
    simpa [H, dropAcross, c] using hφ (.inl e)
  rintro ⟨θ, hp, hn, hz⟩ d
  have hm : Mixed H c := by
    refine ⟨θ, hp, hn, 0, ?_⟩
    rintro (e | e) <;> simp [dropAcross, c, hz]
  let p : E ⊕ E → ℝ := Sum.elim (fun e => max (d e) 0) (fun e => max (-d e) 0)
  have hc : Circulation H p := by
    constructor
    · rintro (e | e) <;> exact le_max_right _ _
    intro v
    simp [H, dropAcross, dotProduct]
  obtain ⟨i, hi⟩ := (reverse_minimax H hs c).mpr hm p hc
  have hd : (fun e => p (.inl e) - p (.inr e)) = d := by
    ext e
    simp [p]
  rw [he, hd] at hi
  exact ⟨i, hi⟩

theorem arc_mixture_iff (q : E → ℝ) (v : V → ℝ) :
    (∀ d, ∃ F : Family G, 0 ≤ energy G q v d F.val) ↔ ArcMixture G q v := by
  unfold ArcMixture
  rw [← signed_minimax]
  simp only [residual_pair]

theorem sparse_criterion [Nonempty V] (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e) :
    (∀ d W, (∀ e, 0 < W e) → FixedC G W d) ↔
      ∀ v q, Circulation G q → Independent G v q →
        (support q).card ≤ 2 * Fintype.card V - 2 → ArcMixture G q v := by
  simp_rw [all_rates_iff_mixed G hs hl, ← reverse_minimax G hs, ← arc_mixture_iff]
  constructor
  · exact fun h v q hq _ _ d => h d v q hq
  intro h d v q hq
  obtain ⟨p, hp, _, hi, hn, _, he⟩ := sparse_reduction G v d q hq
  obtain ⟨F, hf⟩ := h v p hp hi hn d
  exact ⟨F, hf.trans (he _)⟩

end FormalChemResearch.FancherHorowitz
