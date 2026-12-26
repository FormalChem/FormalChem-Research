module

public import FormalChemResearch.FancherHorowitz.Defs

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Chemlib.Foundations.MatrixTree

variable {V E : Type} (G : Graph V E)

/-- Every nonempty set missing the root has an outgoing arc. -/
def Drains (r : V) (T : Finset E) : Prop :=
  ∀ C : Set V, C.Nonempty → r ∉ C → ∃ e ∈ T, G.tail e ∈ C ∧ G.head e ∉ C

def Tree (r : V) (T : Finset E) : Prop :=
  Drains G r T ∧ ∀ U ⊆ T, Drains G r U → T ⊆ U

def Inside (C : Set V) (Z : Finset E) : Prop :=
  ∀ B : Set V, B ⊆ C → B.Nonempty → B ≠ C →
    ∃ e ∈ Z, G.tail e ∈ B ∧ G.head e ∈ C ∧ G.head e ∉ B

variable [Fintype E]

omit [Fintype E] in
theorem prune {r : V} {T : Finset E} (h : Drains G r T) :
    ∃ U ⊆ T, Tree G r U := by
  classical
  obtain ⟨U, hu, hm⟩ := exists_min_image (T.powerset.filter (Drains G r)) card
    ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), h⟩⟩
  obtain ⟨hs, hd⟩ := mem_filter.mp hu
  rw [mem_powerset] at hs
  refine ⟨U, hs, hd, fun W hw hdw => ?_⟩
  exact (eq_of_subset_of_card_le hw (hm W
    (mem_filter.mpr ⟨mem_powerset.mpr (hw.trans hs), hdw⟩))).symm.subset

theorem drains_univ (hs : Strong G) (r : V) : Drains G r univ := by
  classical
  rintro C ⟨a, ha⟩ hr
  obtain ⟨q, hq⟩ := hs a r
  let v (i : V) : ℝ := if i ∈ C then 1 else 0
  by_contra! hn
  have h : q ⬝ᵥ dropAcross G v ≤ 0 := by
    apply sum_nonpos
    intro e he
    apply mul_nonpos_of_nonneg_of_nonpos (hq.1 e)
    by_cases ht : G.tail e ∈ C
    · simp [dropAcross, v, ht, hn e he ht]
    · simp [dropAcross, v, ht]
      split <;> norm_num
  rw [hq.2] at h
  norm_num [v, ha, hr] at h

omit [Fintype E] in
/-- Repair a tree inside C with zero-price arcs, retaining at most one exit.
B is the union of all closed sets avoiding r after deleting tails in C. -/
theorem repair {r : V} {T Z : Finset E} {C : Set V} (ht : Drains G r T)
    (hi : Inside G C Z) :
    ∃ U, Tree G r U ∧ (∀ e ∈ U, e ∈ T ∨ e ∈ Z) ∧
      (∀ e ∈ U, G.tail e ∈ C → G.head e ∉ C → r ∉ C) ∧
      ∀ e ∈ U, G.tail e ∈ C → G.head e ∉ C →
        ∀ f ∈ U, G.tail f ∈ C → G.head f ∉ C → e = f := by
  classical
  let R := (T.filter fun e => G.tail e ∉ C) ∪
    (Z.filter fun e => G.tail e ∈ C ∧ G.head e ∈ C)
  let closed (A : Set V) := r ∉ A ∧ ∀ e ∈ R, G.tail e ∈ A → G.head e ∈ A
  let B : Set V := {a | ∃ A, closed A ∧ a ∈ A}
  have hb : closed B := by
    constructor
    · rintro ⟨A, h, hr⟩
      exact h.1 hr
    · rintro e he ⟨A, h, ha⟩
      exact ⟨A, h, h.2 e he ha⟩
  have cover (A : Set V) (ha : closed A) (hne : A.Nonempty) : C ⊆ A := by
    obtain ⟨e, he, ht', hh⟩ := ht A hne ha.1
    have htc : G.tail e ∈ C := by
      by_contra h
      exact hh (ha.2 e (mem_union_left _ (mem_filter.mpr ⟨he, h⟩)) ht')
    by_contra hn
    obtain ⟨f, hf, hft, hfc, hfa⟩ := hi (A ∩ C) Set.inter_subset_right
      ⟨_, ht', htc⟩ (fun h => hn (h ▸ Set.inter_subset_left (s := A) (t := C)))
    exact hfa ⟨ha.2 f (mem_union_right _ (mem_filter.mpr ⟨hf, hft.2, hfc⟩)) hft.1, hfc⟩
  have sub (e : E) (he : e ∈ R) :
      (e ∈ T ∨ e ∈ Z) ∧ (G.tail e ∈ C → G.head e ∈ C) := by
    simp only [R, mem_union, mem_filter] at he
    tauto
  by_cases h : Drains G r R
  · obtain ⟨U, hu, hu'⟩ := prune G h
    exact ⟨U, hu', fun e he => (sub e (hu he)).1,
      fun e he a b => (b ((sub e (hu he)).2 a)).elim,
      fun e he a b => (b ((sub e (hu he)).2 a)).elim⟩
  unfold Drains at h
  push Not at h
  obtain ⟨A, ha, hr, hcl⟩ := h
  have hne : B.Nonempty := ha.mono fun _ hx => ⟨A, ⟨hr, hcl⟩, hx⟩
  have hcb := cover B hb hne
  obtain ⟨e, he, het, heh⟩ := ht B hne hb.1
  have htc : G.tail e ∈ C := by
    by_contra hn
    exact heh (hb.2 e (mem_union_left _ (mem_filter.mpr ⟨he, hn⟩)) het)
  have hd : Drains G r (insert e R) := by
    intro X hx hrx
    by_contra! hn
    have hcx : closed X := ⟨hrx, fun f hf => hn f (mem_insert_of_mem hf)⟩
    exact heh ⟨X, hcx, hn e (mem_insert_self ..) (cover X hcx hx htc)⟩
  obtain ⟨U, hu, hu'⟩ := prune G hd
  have only (f : E) (hf : f ∈ U) (htf : G.tail f ∈ C) (hhf : G.head f ∉ C) : f = e :=
    (mem_insert.mp (hu hf)).resolve_right fun h => hhf ((sub f h).2 htf)
  refine ⟨U, hu', ?_, fun _ _ _ _ hr' => hb.1 (hcb hr'),
    fun f hf a b g hg c d => (only f hf a b).trans (only g hg c d).symm⟩
  intro f hf
  rcases mem_insert.mp (hu hf) with rfl | h
  · exact Or.inl he
  exact (sub f h).1

end FormalChemResearch.FancherHorowitz
