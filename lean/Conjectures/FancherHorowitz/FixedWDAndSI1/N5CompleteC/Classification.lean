import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Singular
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Degree
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Catalogue

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def excluded := [edges82, edges88, edges92, edges130, edges166, edges167, edges193, edges197, edges225, edges298]

def eligible :=
  [edges52, edges55, edges57, edges61, edges63, edges65, edges113, edges116,
   edges135, edges141, edges144, edges150, edges155, edges156, edges158, edges160,
   edges171, edges172, edges173, edges174, edges175, edges176, edges177, edges179,
   edges181, edges231, edges236, edges239, edges244, edges251, edges252, edges253,
   edges254, edges256, edges262, edges265, edges269, edges276, edges279, edges280,
   edges281, edges282, edges285, edges286, edges287, edges288, edges289, edges290,
   edges291, edges292, edges293, edges294, edges295, edges296, edges297, edges299,
   edges300, edges301, edges302, edges303, edges304, edges305]

theorem census_filter : (catalogue.filter (fun es => decide (4 ≤ (large (graph es)).card))).all
    (fun es => (excluded ++ eligible).contains es) = true := by decide +kernel

theorem classify (G : Graph) [DecidableRel G] (hl : ∀ i, ¬ G i i)
    (hc : ∀ i j, Relation.ReflTransGen G i j) (hs : (arcs G).card ≤ 8) :
    NoK4Minor (underlyingUndir G) ∨ ∃ p : Equiv.Perm V, ∃ es ∈ excluded ++ eligible,
      reindex p G = graph es := by
  by_cases hm : HasK4Minor (underlyingUndir G)
  · obtain ⟨p,es,he,hg⟩ := census.exhaust checked G hl hc hs
    rw [extracted] at he
    have hd : 4 ≤ (large (graph es)).card := by
      have h := (four_large G hm).trans_eq (large_reindex G p).symm
      have aux (H : Graph) [DecidableRel H] (eq : H = graph es) (hh : 4 ≤ (large H).card) :
          4 ≤ (large (graph es)).card := by
        subst H
        convert hh using 3
      exact aux _ hg h
    have ht := List.all_eq_true.mp census_filter es (List.mem_filter.mpr ⟨he,decide_eq_true hd⟩)
    exact Or.inr ⟨p,es,by simpa using ht,hg⟩
  exact Or.inl hm

theorem singular (es : List Edge) (he : es ∈ excluded) (p : V → V → ℝ)
    (hp : ∀ a b, graph es a b → 0 < p a b) (v : V → ℝ) : ¬ IndependentFlowSupport v p := by
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rank_obstruction {(0,1),(0,2),(1,0),(1,2)} {0,1,2} {0,1} 0
      (by decide +kernel) (by decide +kernel) v p fun e he =>
        hp _ _ ((show ∀ e ∈ ({(0,1),(0,2),(1,0),(1,2)} : Finset Edge),
          graph edges82 e.1 e.2 by decide +kernel) e he)
  · exact rank_obstruction {(0,1),(0,2),(1,0),(1,2)} {0,1,2} {0,1} 0
      (by decide +kernel) (by decide +kernel) v p fun e he =>
        hp _ _ ((show ∀ e ∈ ({(0,1),(0,2),(1,0),(1,2)} : Finset Edge),
          graph edges88 e.1 e.2 by decide +kernel) e he)
  · exact rank_obstruction {(0,1),(0,2),(1,0),(1,2)} {0,1,2} {0,1} 0
      (by decide +kernel) (by decide +kernel) v p fun e he =>
        hp _ _ ((show ∀ e ∈ ({(0,1),(0,2),(1,0),(1,2)} : Finset Edge),
          graph edges92 e.1 e.2 by decide +kernel) e he)
  · exact rank_obstruction {(0,1),(0,2),(0,3),(2,1),(2,3)} {0,1,2,3} {0,2} 0
      (by decide +kernel) (by decide +kernel) v p fun e he =>
        hp _ _ ((show ∀ e ∈ ({(0,1),(0,2),(0,3),(2,1),(2,3)} : Finset Edge),
          graph edges130 e.1 e.2 by decide +kernel) e he)
  · exact rank_obstruction {(0,1),(0,2),(0,3),(1,2),(1,3)} {0,1,2,3} {0,1} 0
      (by decide +kernel) (by decide +kernel) v p fun e he =>
        hp _ _ ((show ∀ e ∈ ({(0,1),(0,2),(0,3),(1,2),(1,3)} : Finset Edge),
          graph edges166 e.1 e.2 by decide +kernel) e he)
  · exact rank_obstruction {(0,1),(0,2),(0,3),(1,2),(1,3)} {0,1,2,3} {0,1} 0
      (by decide +kernel) (by decide +kernel) v p fun e he =>
        hp _ _ ((show ∀ e ∈ ({(0,1),(0,2),(0,3),(1,2),(1,3)} : Finset Edge),
          graph edges167 e.1 e.2 by decide +kernel) e he)
  · exact rank_obstruction {(0,1),(0,2),(1,0),(1,2)} {0,1,2} {0,1} 0
      (by decide +kernel) (by decide +kernel) v p fun e he =>
        hp _ _ ((show ∀ e ∈ ({(0,1),(0,2),(1,0),(1,2)} : Finset Edge),
          graph edges193 e.1 e.2 by decide +kernel) e he)
  · exact rank_obstruction {(0,1),(0,2),(1,0),(1,2)} {0,1,2} {0,1} 0
      (by decide +kernel) (by decide +kernel) v p fun e he =>
        hp _ _ ((show ∀ e ∈ ({(0,1),(0,2),(1,0),(1,2)} : Finset Edge),
          graph edges197 e.1 e.2 by decide +kernel) e he)
  · exact rank_obstruction {(0,1),(0,2),(1,0),(1,3),(2,1),(2,3)} {0,1,2,3} {0,1,2} 0
      (by decide +kernel) (by decide +kernel) v p fun e he =>
        hp _ _ ((show ∀ e ∈ ({(0,1),(0,2),(1,0),(1,3),(2,1),(2,3)} : Finset Edge),
          graph edges225 e.1 e.2 by decide +kernel) e he)
  · exact rank_obstruction {(0,1),(0,2),(1,2),(1,3),(3,0),(3,2)} {0,1,2,3} {0,1,3} 0
      (by decide +kernel) (by decide +kernel) v p fun e he =>
        hp _ _ ((show ∀ e ∈ ({(0,1),(0,2),(1,2),(1,3),(3,0),(3,2)} : Finset Edge),
          graph edges298 e.1 e.2 by decide +kernel) e he)

end FancherHorowitz.FixedWDAndSI1.N5
