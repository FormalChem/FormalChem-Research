module

public import FormalChemResearch.FancherHorowitz.BranchBoundary

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
open Finset Relation
open scoped Classical

variable {V : Type} {H : V → V → Prop} {B : Fin 4 → Finset V}

private theorem one_side {s : V} {P : V → Prop}
    (sep : ∀ ⦃x y⦄, H x y → x ≠ s → y ≠ s → (P x ↔ P y))
    (hc : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, InducedReachable H (B i) x y)
    (he : ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, H x y)
    {e : Fin 4} (hs : ∀ i, i ≠ e → s ∉ B i)
    {i x} (hi : i ≠ e) (hx : x ∈ B i) (hp : P x) :
    ∀ j, j ≠ e → ∀ y ∈ B j, P y := by
  have same (j) (hj : j ≠ e) (a) (ha : a ∈ B j) (b) (hb : b ∈ B j) : P a ↔ P b := by
    have h := hc j a ha b hb
    clear ha hb
    induction h with
    | refl => rfl
    | tail _ g ih => exact ih.trans (sep g.2.2 (fun h => hs j hj (h ▸ g.1))
        (fun h => hs j hj (h ▸ g.2.1)))
  intro j hj y hy
  by_cases h : i = j
  · subst j
    exact (same i hi x hx y hy).mp hp
  obtain ⟨a,ha,b,hb,g⟩ := he i j h
  exact (same j hj b hb y hy).mp ((sep g (fun h => hs i hi (h ▸ ha))
    (fun h => hs j hj (h ▸ hb))).mp ((same i hi x hx a ha).mp hp))

private theorem project_minor {R : V → V → Prop} (f : V → V)
    (hom : ∀ x y, H x y → f x = f y ∨ R (f x) (f y))
    (hn : ∀ i, (B i).Nonempty) (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (hc : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, InducedReachable H (B i) x y)
    (he : ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, H x y)
    {e : Fin 4} {s : V} (hs : ∀ i, i ≠ e → s ∉ B i)
    (fixed : ∀ i, i ≠ e → ∀ x ∈ B i, f x = x)
    (pic : ∀ x, f x = x ∨ f x = s) : HasK4Minor R := by
  have diff (i j) (h : i ≠ j) (x) (hx : x ∈ B i) (y) (hy : y ∈ B j) : f x ≠ f y := by
    intro hxy
    have neq : x ≠ y := fun g => disjoint_left.mp (hd h) hx (g.symm ▸ hy)
    by_cases hi : i = e
    · subst i
      rw [fixed j h.symm y hy] at hxy
      exact (pic x).elim (fun g => neq (g.symm.trans hxy)) (fun g => hs j h.symm (g ▸ hxy.symm ▸ hy))
    rw [fixed i hi x hx] at hxy
    rcases pic y with g | g
    · exact neq (hxy.trans g)
    exact hs i hi ((hxy.trans g) ▸ hx)
  refine ⟨fun i => (B i).image f,fun i => (hn i).image f,?_,?_,?_⟩
  · intro i j h
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,g⟩ := mem_image.mp hz'
    exact diff i j h x hx y hy g.symm
  · intro i a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have h := hc i x hx y hy
    clear hx hy ha hb
    induction h with
    | refl => exact .refl
    | tail _ g ih =>
      rcases hom _ _ g.2.2 with h | h
      · rw [← h]; exact ih
      exact ih.tail ⟨mem_image_of_mem _ g.1,mem_image_of_mem _ g.2.1,h⟩
  · intro i j h
    obtain ⟨x,hx,y,hy,g⟩ := he i j h
    exact ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,(hom x y g).resolve_left
      (diff i j h x hx y hy)⟩

theorem glue_minorFree {L R : V → V → Prop} (s : V) (P : V → Prop)
    (hl : ∀ ⦃x y⦄, L x y → (x = s ∨ P x) ∧ (y = s ∨ P y))
    (hr : ∀ ⦃x y⦄, R x y → (x = s ∨ ¬ P x) ∧ (y = s ∨ ¬ P y))
    (ml : NoK4Minor L) (mr : NoK4Minor R) : NoK4Minor (fun x y => L x y ∨ R x y) := by
  rintro ⟨B,hn,hd,hc,he⟩
  obtain ⟨e,hs⟩ := exceptional hd s
  obtain ⟨x,hx⟩ := hn (e.succAbove 0)
  have sep : ∀ ⦃a b⦄, L a b ∨ R a b → a ≠ s → b ≠ s → (P a ↔ P b) := by
    rintro a b (h|h) ha hb
    · exact iff_of_true ((hl h).1.resolve_left ha) ((hl h).2.resolve_left hb)
    exact iff_of_false ((hr h).1.resolve_left ha) ((hr h).2.resolve_left hb)
  by_cases h : P x
  · have stay := one_side sep hc he hs (e.succAbove_ne 0) hx h
    apply ml
    refine project_minor (fun y => if P y then y else s) ?_ hn hd hc he hs
      (fun i hi y hy => ite_eq_left (stay i hi y hy)) (fun y => by split <;> simp)
    rintro a b (g|g)
    · obtain ⟨ha,hb⟩ := hl g
      right
      grind
    obtain ⟨ha,hb⟩ := hr g
    left
    grind
  have stay := one_side (P := fun y => ¬ P y) (fun {_ _} g a b => not_congr (sep g a b))
    hc he hs (e.succAbove_ne 0) hx h
  apply mr
  refine project_minor (fun y => if P y then s else y) ?_ hn hd hc he hs
    (fun i hi y hy => ite_eq_right (stay i hi y hy)) (fun y => by split <;> simp)
  rintro a b (g|g)
  · obtain ⟨ha,hb⟩ := hl g
    left
    grind
  obtain ⟨ha,hb⟩ := hr g
  right
  grind

end FormalChemResearch.FancherHorowitz.FiniteGraph
