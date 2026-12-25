module

public import FormalChemResearch.ZZUnimodality.BlockGraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open Finset Polynomial
open scoped Classical
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

def free (s : Finset V) : Prop := (s : Set V).Pairwise fun x y => ¬ G.Adj x y

def indOn (s : Finset V) : ℕ[X] :=
  ∑ t ∈ s.powerset, if free G t then X^t.card else 0

def avoid (v : V) (s : Finset V) := s.filter fun w => ¬ G.Adj v w

omit [DecidableEq V] in
theorem indOn_univ [Fintype V] : indOn G univ = independencePoly G := by
  simp [indOn, independencePoly, independentSets, sum_filter, free]
  apply Finset.sum_congr rfl
  intro t _
  congr 1

theorem delete_vertex {v : V} {s : Finset V} (hv : v ∉ s) :
    indOn G (insert v s) = indOn G s + X * indOn G (avoid G v s) := by
  have eq : (avoid G v s).powerset =
      s.powerset.filter (fun t => ∀ w ∈ t, ¬ G.Adj v w) := by
    ext t
    simp only [mem_powerset, mem_filter, avoid, subset_iff]
    grind
  rw [indOn, sum_powerset_insert hv, indOn, indOn, eq, sum_filter, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro t ht
  have h : v ∉ t := notMem_mono (mem_powerset.mp ht) hv
  have he : free G (insert v t) ↔ free G t ∧ ∀ w ∈ t, ¬G.Adj v w := by
    unfold free
    rw [coe_insert, Set.pairwise_insert_of_notMem h]
    exact and_congr_right' ⟨fun f w hw => (f w hw).1, fun f w hw =>
      ⟨f w hw,fun hn => f w hw hn.symm⟩⟩
  rw [card_insert_of_notMem h]
  simp only [he, pow_succ', ite_and]
  split_ifs <;> simp

/-- A straight extension adds a clique of twins adjacent to the angular
root. Its vertices have no neighbours in the child forest. -/
theorem extend_clique (s : Finset V) (v : V) (hv : v ∉ s) (c : Finset V)
    (hc : Disjoint c (insert v s))
    (hn : ∀ x ∈ c, ∀ y ∈ insert v s ∪ c, x ≠ y →
      (G.Adj x y ↔ y = v ∨ y ∈ c)) :
    indOn G (insert v s ∪ c) =
      indOn G s + X * indOn G (avoid G v s) + C c.card * X * indOn G s := by
  induction c using Finset.induction_on with
  | empty => simp [delete_vertex G hv]
  | @insert x c hx ih =>
    have hxc : x ∉ insert v s := disjoint_left.mp hc (mem_insert_self ..)
    have hxc' : x ∉ insert v s ∪ c := by simp only [mem_union, hxc, hx, or_self, not_false_eq_true]
    have hd : Disjoint c (insert v s) := Disjoint.mono_left (subset_insert ..) hc
    have ht := ih hd (by
      intro a ha b hb hab
      rw [hn a (mem_insert_of_mem ha) b (by grind) hab]
      simp [show b ≠ x from by rintro rfl; contradiction])
    have he : avoid G x (insert v s ∪ c) = s := by
      ext y
      rw [avoid, mem_filter]
      by_cases hy : y ∈ insert v s ∪ c
      · rw [hn x (mem_insert_self ..) y (by grind) (by rintro rfl; contradiction)]
        have hdis : y ∈ c → y ∉ s := fun h h' => disjoint_left.mp hd h (mem_insert_of_mem h')
        grind
      · grind
    rw [union_insert, delete_vertex G hxc', he, ht, card_insert_of_notMem hx, map_add, map_one]
    ring

end FormalChemResearch.ZZ
