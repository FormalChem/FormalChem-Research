module

public import FormalChemResearch.ZZUnimodality.Recurrence

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open Finset Polynomial
open scoped Classical
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

omit [DecidableEq V] in
theorem ind_empty : indOn G ∅ = 1 := by simp [indOn, free]

theorem ind_factor (s t : Finset V)
    (hd : ∀ a ∈ s, ∀ b ∈ t, a ≠ b ∧ ¬G.Adj a b) :
    indOn G (s ∪ t) = indOn G s * indOn G t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp [ind_empty]
    have hxt : x ∉ t := fun h => (hd x hx x h).1 rfl
    have hne : x ∉ s.erase x ∪ t := by simp [hxt]
    have he : avoid G x (s.erase x ∪ t) = avoid G x (s.erase x) ∪ t := by
      have hsub (b : V) (hb : b ∈ t) := (hd x hx b hb).2
      ext b
      simp only [avoid,mem_filter,mem_union]
      grind
    have hdel : indOn G s = indOn G (s.erase x) + X*indOn G (avoid G x (s.erase x)) := by
      simpa [insert_erase hx] using delete_vertex G (s := s.erase x) (notMem_erase x s)
    have hu : s ∪ t = insert x (s.erase x ∪ t) := by rw [← insert_union, insert_erase hx]
    have hd' (a : V) (ha : a ∈ s.erase x) := hd a (mem_of_mem_erase ha)
    have hs : avoid G x (s.erase x) ⊆ s.erase x := filter_subset ..
    rw [hu, delete_vertex G hne, he, ih _ (erase_ssubset hx) hd',
      ih _ (Finset.ssubset_of_subset_of_ssubset hs (erase_ssubset hx)) (fun a ha => hd' a (hs ha)),hdel]
    ring

def lattice : SimpleGraph Cell where
  Adj := Adj
  symm := by
    constructor
    intro a b
    rw [adj_iff_bounds, adj_iff_bounds]
    rintro ⟨ne,h⟩
    exact ⟨ne.symm,by omega⟩
  loopless := ⟨fun _ h => ((adj_iff_bounds _ _).mp h).1 rfl⟩

def shifted (H : System) := (indOn lattice H).comp (X+1)

theorem shifted_add {x : Cell} {s : System} (h : x ∉ s) :
    shifted (insert x s) = shifted s + (X+1)*shifted (avoid lattice x s) := by
  simp only [shifted,delete_vertex lattice h,add_comp,mul_comp,X_comp]

theorem shifted_mul (s t : System) (h : ∀ a ∈ s, ∀ b ∈ t, a ≠ b ∧ ¬Adj a b) :
    shifted (s ∪ t) = shifted s * shifted t := by
  rw [shifted,ind_factor lattice s t h,mul_comp]
  rfl

end FormalChemResearch.ZZ
