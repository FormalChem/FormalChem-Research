module

public import FormalChemResearch.FancherHorowitz.Optimization

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Chemlib.Foundations.MatrixTree
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype E]

def zeros (d : E → ℝ) := univ.filter fun e => d e = 0
def Signed (v : V → ℝ) (d : E → ℝ) : Prop :=
  ∀ e, (v (G.tail e) = 1 → 0 ≤ d e) ∧ (v (G.tail e) = 0 → d e ≤ 0)

theorem sink [Fintype V] (Z : Finset E) (h : ¬∀ r, Drains G r Z) :
    ∃ C : Set V, C.Nonempty ∧ (∃ r, r ∉ C) ∧ Inside G C Z ∧
      ∀ e ∈ Z, G.tail e ∈ C → G.head e ∈ C := by
  let P (C : Set V) := C.Nonempty ∧ (∃ r, r ∉ C) ∧
    ∀ e ∈ Z, G.tail e ∈ C → G.head e ∈ C
  unfold Drains at h
  push Not at h
  obtain ⟨r, C, hc, hr, he⟩ := h
  obtain ⟨A, ha, hm⟩ := exists_min_image (univ.filter P) (fun A => A.toFinset.card)
    ⟨C, mem_filter.mpr ⟨mem_univ _, hc, ⟨r, hr⟩, he⟩⟩
  obtain ⟨ha', ⟨a, hn⟩, hh⟩ := (mem_filter.mp ha).2
  refine ⟨A, ha', ⟨a, hn⟩, ?_, hh⟩
  intro B hb hb' hne
  by_contra! hf
  have hp : P B := ⟨hb', ⟨a, fun h => hn (hb h)⟩,
    fun e h1 h2 => hf e h1 h2 (hh e h1 (hb h2))⟩
  have le := hm B (mem_filter.mpr ⟨mem_univ _, hp⟩)
  have sub : B.toFinset ⊆ A.toFinset := by simpa using hb
  exact hne (by simpa using eq_of_subset_of_card_le sub le)

def delta (q : E → ℝ) (v : V → ℝ) (C : Set V) :=
  q ⬝ᵥ gap G v (exitCost G C) (floorCost C)

private theorem delta_sign (q : E → ℝ) (hq : Circulation G q)
    (v : V → ℝ) (hv : ∀ a, v a = 0 ∨ v a = 1) (C : Set V) :
    ((∀ e, G.tail e ∈ C → G.head e ∉ C → v (G.tail e) = 0) → delta G q v C ≤ 0) ∧
    ((∀ e, G.tail e ∈ C → G.head e ∉ C → v (G.tail e) = 1) → 0 ≤ delta G q v C) := by
  have id (b : ℝ) : delta G q v C = ∑ e, q e *
      (gap G v (exitCost G C) (floorCost C) e -
        dropAcross G (fun a => floorCost C a * (v a - b)) e) := by
    simp only [mul_sub, sum_sub_distrib]
    exact (sub_zero _).symm.trans (congrArg (_ - ·) (hq.2 _).symm)
  constructor
  · intro h
    rw [id 0]
    apply sum_nonpos
    intro e _
    apply mul_nonpos_of_nonneg_of_nonpos (hq.1 e)
    have ht := h e
    have hh := hv (G.head e)
    unfold gap dropAcross exitCost floorCost
    by_cases ha : G.tail e ∈ C <;> by_cases hb : G.head e ∈ C <;>
      simp [ha, hb] at ht ⊢ <;> grind
  · intro h
    rw [id 1]
    apply sum_nonneg
    intro e _
    apply mul_nonneg (hq.1 e)
    have ht := h e
    have hh := hv (G.head e)
    unfold gap dropAcross exitCost floorCost
    by_cases ha : G.tail e ∈ C <;> by_cases hb : G.head e ∈ C <;>
      simp [ha, hb] at ht ⊢ <;> grind

theorem choose_shift (hs : Strong G) (q : E → ℝ) (hq : Circulation G q)
    (v : V → ℝ) (hv : ∀ a, v a = 0 ∨ v a = 1) (d : E → ℝ) (hd : Signed G v d)
    (C : Set V) (hc : C.Nonempty) (hr : ∃ r, r ∉ C)
    (hz : ∀ e ∈ zeros d, G.tail e ∈ C → G.head e ∈ C) :
    ∃ t : ℝ, 0 ≤ t * delta G q v C ∧ Signed G v (d - t • exitCost G C) ∧
      zeros d ⊂ zeros (d - t • exitCost G C) := by
  let L := univ.filter fun e => G.tail e ∈ C ∧ G.head e ∉ C ∧ v (G.tail e) = 1
  let R := univ.filter fun e => G.tail e ∈ C ∧ G.head e ∉ C ∧ v (G.tail e) = 0
  have hsub (t : ℝ) : zeros d ⊆ zeros (d - t • exitCost G C) := by
    intro e he
    have h : ¬(G.tail e ∈ C ∧ G.head e ∉ C) := fun h => h.2 (hz e he h.1)
    simp [zeros, exitCost, h, (mem_filter.mp he).2]
  have step (e : E) (ha : G.tail e ∈ C) (hb : G.head e ∉ C)
      (hl : ∀ f ∈ L, d e ≤ d f)
      (hr' : ∀ f ∈ R, d f ≤ d e) :
      Signed G v (d - d e • exitCost G C) ∧ zeros d ⊂ zeros (d - d e • exitCost G C) := by
    refine ⟨?_, hsub _, fun hn => hb (hz e (hn ?_) ha)⟩
    · intro f
      by_cases h : G.tail f ∈ C ∧ G.head f ∉ C
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, exitCost, ite_eq_left h, mul_one]
        exact ⟨fun h1 => sub_nonneg.mpr (hl f (mem_filter.mpr ⟨mem_univ _, h.1, h.2, h1⟩)),
          fun h0 => sub_nonpos.mpr (hr' f (mem_filter.mpr ⟨mem_univ _, h.1, h.2, h0⟩))⟩
      simpa [exitCost, h] using hd f
    · simp [zeros, exitCost, ha, hb]
  have cases' : (L.Nonempty ∧ 0 ≤ delta G q v C) ∨ (R.Nonempty ∧ delta G q v C ≤ 0) := by
    obtain ⟨r, hr⟩ := hr
    obtain ⟨e, _, ha, hb⟩ := drains_univ G hs r C hc hr
    obtain ⟨h0, h1⟩ := delta_sign G q hq v hv C
    by_cases hl : L.Nonempty
    · by_cases hp : 0 ≤ delta G q v C
      · exact Or.inl ⟨hl, hp⟩
      right
      refine ⟨?_, le_of_not_ge hp⟩
      by_contra hn
      exact hp (h1 fun f a b => (hv _).resolve_left fun h =>
        hn ⟨f, mem_filter.mpr ⟨mem_univ _, a, b, h⟩⟩)
    have hh : ∀ f, G.tail f ∈ C → G.head f ∉ C → v (G.tail f) = 0 :=
      fun f a b => (hv _).resolve_right fun h => hl ⟨f, mem_filter.mpr ⟨mem_univ _, a, b, h⟩⟩
    exact Or.inr ⟨⟨e, mem_filter.mpr ⟨mem_univ _, ha, hb, hh e ha hb⟩⟩, h0 hh⟩
  rcases cases' with ⟨hl, hp⟩ | ⟨hr', hp⟩
  · obtain ⟨e, he, hm⟩ := exists_min_image L d hl
    obtain ⟨ha, hb, hv'⟩ := (mem_filter.mp he).2
    have hn := (hd e).1 hv'
    have ht := mul_nonneg hn hp
    exact ⟨d e, ht, step e ha hb hm fun f hf =>
      ((hd f).2 (mem_filter.mp hf).2.2.2).trans hn⟩
  · obtain ⟨e, he, hm⟩ := exists_max_image R d hr'
    obtain ⟨ha, hb, hv'⟩ := (mem_filter.mp he).2
    have hn := (hd e).2 hv'
    have ht := mul_nonneg_of_nonpos_of_nonpos hn hp
    exact ⟨d e, ht, step e ha hb (fun f hf =>
      hn.trans ((hd f).1 (mem_filter.mp hf).2.2.2)) hm⟩

end FormalChemResearch.FancherHorowitz
