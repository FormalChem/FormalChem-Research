module

public import FormalChemResearch.FancherHorowitz.Sparse

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Matrix Chemlib.Foundations.MatrixTree
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype E]

/-- A nonempty set of edges with exactly one incoming and one outgoing
edge at each visited vertex, and no proper nonempty closed subset. -/
structure Cycle (S : Finset E) : Prop where
  nonempty : S.Nonempty
  tails : Set.InjOn G.tail ↑S
  heads : Set.InjOn G.head ↑S
  same : S.image G.tail = S.image G.head
  connected : ∀ B : Finset V, B.Nonempty → B ⊆ S.image G.tail →
    (∀ e ∈ S, G.tail e ∈ B → G.head e ∈ B) → B = S.image G.tail

omit [Fintype E] in
theorem cycle_telescope {S : Finset E} (h : Cycle G S) (v : V → ℝ) :
    ∑ e ∈ S, dropAcross G v e = 0 := by
  unfold dropAcross
  rw [sum_sub_distrib, ← sum_image h.tails, ← sum_image h.heads, h.same, sub_self]

variable [Fintype V]

theorem cycle_exists {q : E → ℝ} (hq : Circulation G q) (hn : (support q).Nonempty) :
    ∃ S ⊆ support q, Cycle G S := by
  let P (A : Finset V) := A.Nonempty ∧
    ∀ a ∈ A, ∃ e ∈ support q, G.tail e = a ∧ G.head e ∈ A
  have h : P ((support q).image G.tail) := by
    refine ⟨hn.image _, ?_⟩
    intro a ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    refine ⟨e, he, rfl, ?_⟩
    by_contra hb
    let v (a : V) : ℝ := if a = G.head e then 1 else 0
    have h0 (i : E) : q i * dropAcross G v i ≤ 0 := by
      by_cases hi : 0 < q i
      · have ht : G.tail i ≠ G.head e := fun h =>
          hb (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, h⟩)
        apply mul_nonpos_of_nonneg_of_nonpos hi.le
        simp [dropAcross, v, ht]
        split <;> norm_num
      rw [le_antisymm (le_of_not_gt hi) (hq.1 i), zero_mul]
    have ht : G.tail e ≠ G.head e := fun h => hb (mem_image.mpr ⟨e, he, h⟩)
    have neg : q e * dropAcross G v e < 0 := by
      simpa [dropAcross, v, ht] using (mem_filter.mp he).2
    exact (hq.2 v).not_lt (sum_neg' (fun i _ => h0 i) ⟨e, mem_univ _, neg⟩)
  obtain ⟨A, ha, hm⟩ := exists_min_image (univ.filter P) card
    ⟨_, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  obtain ⟨hne, hA⟩ := (mem_filter.mp ha).2
  have : Nonempty E := ⟨hn.choose⟩
  choose! f hf ht hh using hA
  let S := A.image f
  have eq : S.image G.tail = A := by
    rw [show S = A.image f from rfl, image_image]
    exact image_congr (g := id) (fun i hi => ht i hi) |>.trans image_id
  have minimal (B : Finset V) (hb : B.Nonempty) (hs : B ⊆ A)
      (hc : ∀ i ∈ B, G.head (f i) ∈ B) : B = A :=
    eq_of_subset_of_card_le hs (hm B (mem_filter.mpr ⟨mem_univ _, hb,
      fun i hi => ⟨_, hf i (hs hi), ht i (hs hi), hc i hi⟩⟩))
  have sub : S.image G.head ⊆ A := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    exact hh a ha
  have same := minimal _ ((hne.image f).image G.head) sub
    (fun i hi => mem_image.mpr ⟨_, mem_image_of_mem f (sub hi), rfl⟩)
  have cardS : S.card = A.card :=
    le_antisymm card_image_le (eq ▸ card_image_le (s := S) (f := G.tail))
  refine ⟨S, image_subset_iff.mpr hf, hne.image f, card_image_iff.mp (by rw [eq, cardS]),
    card_image_iff.mp ?_, eq.trans same.symm, ?_⟩
  · exact (congrArg card same).trans cardS.symm
  intro B hb hs hc
  rw [eq] at hs ⊢
  exact minimal B hb hs fun i hi => hc _ (mem_image_of_mem f (hs hi)) (by rwa [ht i (hs hi)])

theorem cycles_suffice (c : E → ℝ) (h : ∀ S, Cycle G S → 0 ≤ ∑ e ∈ S, c e)
    (q : E → ℝ) (hq : Circulation G q) : 0 ≤ q ⬝ᵥ c := by
  by_cases hn : (support q).Nonempty
  · obtain ⟨S, hs, hc⟩ := cycle_exists G hq hn
    obtain ⟨i, hi, hm⟩ := exists_min_image S q hc.nonempty
    have hp : 0 < q i := (mem_filter.mp (hs hi)).2
    let z (e : E) := if e ∈ S then q i else 0
    have hz (u : E → ℝ) : z ⬝ᵥ u = q i * ∑ e ∈ S, u e := by
      simp [z, dotProduct, ite_mul, mul_sum]
    have hp' : Circulation G (q - z) := by
      constructor
      · intro e
        apply sub_nonneg.mpr
        by_cases he : e ∈ S
        · simpa [z, he] using hm e he
        simpa [z, he] using hq.1 e
      intro v
      rw [sub_dotProduct, hz, cycle_telescope G hc, hq.2, mul_zero, sub_zero]
    have sub : support (q - z) ⊂ support q := by
      constructor
      · intro e he
        by_cases ha : e ∈ S
        · exact hs ha
        simpa [support, z, ha] using he
      · intro he
        have := he (hs hi)
        simp [support, z, hi] at this
    have ih := cycles_suffice c h (q - z) hp'
    rw [sub_dotProduct, hz] at ih
    exact (mul_nonneg hp.le (h S hc)).trans (sub_nonneg.mp ih)
  have he : q = 0 := by
    ext i
    exact le_antisymm (le_of_not_gt fun hi => hn
      ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩) (hq.1 i)
  rw [he, zero_dotProduct]
termination_by (support q).card
decreasing_by exact card_lt_card sub

end FormalChemResearch.FancherHorowitz
