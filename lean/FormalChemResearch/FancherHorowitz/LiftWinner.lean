module

public import FormalChemResearch.FancherHorowitz.SupportMatrix

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
open Finset Matrix Relation Chemlib.Foundations.MatrixTree
open scoped Classical
variable {n : ℕ} {E : Type} [Fintype E] (G : Graph (Fin n) E)
variable {q : E → ℝ} {v : Fin n → ℝ}

theorem lift_winner (hl : ∀ e, G.tail e ≠ G.head e)
    (hi : Independent G v q) (hq : Circulation G q) (d : E → ℝ)
    (h : Wins (relation G q) (matrix G q) v (asData G q d)) :
    ∃ F : Family G, 0 ≤ energy G q v d F.val := by
  obtain ⟨A,hu,hw⟩ := h
  let P (i : Fin n) := (A i).parent
  let F (r : Fin n) := (support q).filter (fun e => G.tail e ≠ r ∧ P r (G.tail e) = G.head e)
  have hd (r : Fin n) : Describes G r (F r) (P r) := by
    refine ⟨(A r).root_fixed,fun e he => (mem_filter.mp he).2,fun i hi' => ?_⟩
    obtain ⟨e,he,eq⟩ := mem_image.mp ((A r).valid_edge i hi')
    obtain ⟨ht,hh⟩ := Prod.mk.inj eq
    refine ⟨e,⟨mem_filter.mpr ⟨he,ht ▸ hi',?_⟩,ht⟩,?_⟩
    · rw [ht,hh]
    rintro f ⟨hf,hf'⟩
    apply simple_support G hi (mem_filter.mp hf).1 he
    exact Prod.ext (hf'.trans ht.symm) (((mem_filter.mp hf).2.2.symm.trans
      (congrArg (P r) hf')).trans hh.symm)
  have ht (i : Fin n) : Tree G i (F i) := (rooted_iff G (hd i)).mpr (A i).legal.1
  have sub {e} (he : e ∈ channels F) : e ∈ support q := by
    obtain ⟨i,_,h'⟩ := mem_biUnion.mp he
    exact (mem_filter.mp h').1
  have ha : Exchange.Admissible (relation G q) P := fun i => (A i).legal
  have hr : Exchange.Rigid (relation G q) P := by
    intro R hR he
    have eq := hu (fun i => ⟨R i,hR i⟩) he
    exact funext fun i => congrArg Row.parent (congrFun eq i)
  obtain ⟨L,hL⟩ := (Exchange.csf_induction (fun i => (ha i).1) (Exchange.unique_csf ha hr)).1
  have hdom := channel_dominance G hl ht (fun he hf h1 h2 =>
    simple_support G hi (sub he) (sub hf) (Prod.ext h1 h2)) hd hL
  have hcost (i : Fin n) : totalData (asData G q d) A i = factors F d i := by
    rw [totalData_parent]
    symm
    apply sum_bij (fun e _ => G.tail e)
    · exact fun e he => mem_erase.mpr ⟨((hd i).edge e he).1,mem_univ _⟩
    · exact fun e he f hf eq => ((hd i).out _ ((hd i).edge f hf).1).unique ⟨he,eq⟩ ⟨hf,rfl⟩
    · intro j hj
      obtain ⟨e,h',_⟩ := (hd i).out _ (mem_erase.mp hj).1
      exact ⟨e,h'.1,h'.2⟩
    intro e he
    change d e = asData G q d (G.tail e,P i (G.tail e))
    rw [((hd i).edge e he).2]
    exact (asData_pair G hi d e (mem_filter.mp he).1).symm
  refine ⟨⟨F,dominant_unique G F hdom⟩,hw.trans_eq ?_⟩
  let f := fun a : Fin n × Fin n =>
    (v a.1 - v a.2) * (totalData (asData G q d) A a.1 + asData G q d a)
  refine (push_sum G hi hq f).trans ?_
  apply sum_congr rfl
  intro e _
  by_cases h : e ∈ support q
  · dsimp only [f]
    rw [asData_pair G hi d e h,hcost]
    rfl
  have hz : q e = 0 := le_antisymm (le_of_not_gt fun hp => h (mem_filter.mpr ⟨mem_univ _,hp⟩)) (hq.1 e)
  simp [hz]

theorem support_connected (hs : Strong (G.restrict (support q))) :
    ∀ i j, ReflTransGen (relation G q) i j := by
  intro i j
  induction (strong_iff_reachable _).mp hs i j with
  | refl => exact .refl
  | @tail a b _ h ih =>
    obtain ⟨e,rfl,rfl⟩ := h
    exact ih.tail (mem_image_of_mem _ e.property)

theorem support_loopless (hl : ∀ e, G.tail e ≠ G.head e) (i : Fin n) :
    ¬ relation G q i i := by
  intro h
  obtain ⟨e,_,he⟩ := mem_image.mp h
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  exact hl e (h1.trans h2.symm)

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
