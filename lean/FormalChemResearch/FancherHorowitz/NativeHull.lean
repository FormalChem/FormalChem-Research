module

public import FormalChemResearch.FancherHorowitz.ChannelLift

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
open Finset
open scoped Classical

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {M : Network n E} {r : Fin n}

namespace LabelledRow
def edges (t : LabelledRow M r) := univ.image t.outChan

theorem mem (t : LabelledRow M r) (e : E) : e ∈ t.edges ↔ t.multiUsesChan e := by
  simp [edges,multiUsesChan_iff]

theorem inj (t : LabelledRow M r) : Function.Injective t.outChan := by
  intro i j h
  apply Subtype.ext
  rw [← t.src_outChan i, ← t.src_outChan j,h]

theorem describes (t : LabelledRow M r) :
    Describes M.toGraph r t.edges t.toRootedTree.parent := by
  refine ⟨t.toRootedTree.root_fixed,?_,fun i hi => ?_⟩
  · intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    change M.src _ ≠ r ∧ t.toRootedTree.parent (M.src _) = M.tgt _
    rw [src_outChan,tgt_outChan]
    exact ⟨j.property,rfl⟩
  refine ⟨t.outChan ⟨i,hi⟩,⟨mem_image_of_mem _ (mem_univ _),t.src_outChan _⟩,?_⟩
  rintro e ⟨he,ht⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  exact congrArg t.outChan (Subtype.ext ((t.src_outChan j).symm.trans ht))

theorem tree (t : LabelledRow M r) : Tree M.toGraph r t.edges :=
  (rooted_iff _ t.describes).mpr t.toRootedTree.legal.1

theorem edges_injective : Function.Injective (edges (M := M) (r := r)) := by
  intro t u h
  apply ext
  intro i
  exact (t.describes.out _ i.property).unique
    ⟨mem_image_of_mem _ (mem_univ _),t.src_outChan i⟩
    ⟨h.symm ▸ (show u.outChan i ∈ u.edges from mem_image_of_mem _ (mem_univ _)),u.src_outChan i⟩

theorem edges_onto (T : Finset E) (h : Tree M.toGraph r T) :
    ∃ t : LabelledRow M r, t.edges = T := by
  obtain ⟨p,hp⟩ := describe_tree _ M.loopless h
  choose f hf using fun i : {j // j ≠ r} => (hp.out i i.property).exists
  have hf' (i) : f i ∈ M.channels i.val (p i.val) := by
    have he := hp.edge (f i) (hf i).1
    exact Network.mem_channels.mpr ⟨(hf i).2,he.2.symm.trans (congrArg p (hf i).2)⟩
  let t : Row M.underlying r :=
    ⟨p,(rooted_iff _ hp).mp h, fun i hi => ⟨f ⟨i,hi⟩,Network.mem_channels.mp (hf' _)⟩⟩
  refine ⟨⟨t,fun i => ⟨f i,hf' i⟩⟩,Subset.antisymm ?_ ?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (hf i).1
  intro e he
  let i := (⟨M.src e,(hp.edge e he).1⟩ : {j // j ≠ r})
  exact mem_image.mpr ⟨i,mem_univ _,(hp.out _ i.property).unique (hf i) ⟨he,rfl⟩⟩

theorem mass (w : E → ℝ) (t : LabelledRow M r) :
    massOf w t.edges = labelMass w t := prod_image t.inj.injOn

theorem sum_edges (M : Network n E) (i : Fin n) (f : Finset E → ℝ) :
    ∑ t : LabelledRow M i, f t.edges = ∑ T ∈ trees M.toGraph i, f T := by
  apply sum_bij (fun t _ => t.edges)
  · exact fun t _ => mem_filter.mpr ⟨mem_univ _,t.tree⟩
  · exact fun _ _ _ _ h => edges_injective h
  · intro T h
    obtain ⟨t,he⟩ := edges_onto (M := M) T (mem_filter.mp h).2
    exact ⟨t,mem_univ _,he⟩
  exact fun _ _ => rfl

end LabelledRow

def forget (A : LabelledProfile M) := fun i => (A i).edges

theorem strict_forget {A : LabelledProfile M} (h : StrictLabels M A) :
    Dominant M.toGraph (forget A) := by
  obtain ⟨w,hp,hw⟩ := h
  refine ⟨fun i => (A i).tree,fun e => Real.log (w e),fun i T ht hn => ?_⟩
  obtain ⟨t,rfl⟩ := LabelledRow.edges_onto (M := M) T ht
  have logeq (s : LabelledRow M i) :
      cost (fun e => Real.log (w e)) s.edges = Real.log (labelMass w s) := by
    rw [← LabelledRow.mass,massOf,Real.log_prod (fun e _ => (hp e).ne')]
    rfl
  unfold forget
  rw [logeq,logeq]
  exact Real.log_lt_log (prod_pos fun a _ => hp (t.outChan a))
    (hw i t (fun he => hn (congrArg LabelledRow.edges he)))

theorem label_marginal (M : Network n E) (w : E → ℝ) (i : Fin n) (e : E) :
    marginal M.toGraph w i e = labelProb M w i e := by
  unfold marginal treeSum
  rw [← LabelledRow.sum_edges,← LabelledRow.sum_edges]
  simp [LabelledRow.mass,LabelledRow.mem,labelProb,labelTotal,mul_ite]

theorem native_hull {w : E → ℝ} (h : LabelHull M w) :
    ∃ θ : Family M.toGraph → ℝ, (∀ F, 0 ≤ θ F) ∧ ∑ F, θ F = 1 ∧
      RatesA M.toGraph w θ ∧ ∀ z, RatesB M.toGraph w θ z := by
  obtain ⟨p,hn,hs,ht,he⟩ := h
  let θ (F : Family M.toGraph) := ∑ A, if forget A = F.val then p A else 0
  have eq (f : (Fin n → Finset E) → ℝ) :
      (∑ F, θ F * f F.val) = ∑ A, p A * f (forget A) := by
    simp only [θ,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro A _
    by_cases ha : StrictLabels M A
    · let F : Family M.toGraph := ⟨forget A,dominant_unique _ _ (strict_forget ha)⟩
      rw [sum_eq_single F]
      · exact ite_eq_left rfl
      · intro U _ hne
        exact ite_eq_right fun h' => hne (Subtype.ext h'.symm)
      simp
    simp [hs A ha]
  have ha : RatesA M.toGraph w θ := by
    intro i e
    rw [label_marginal,he]
    have hx := eq (fun A => incidence A i e)
    simp only [mixture]
    convert hx.symm using 1
    simp [labelEntry,incidence,forget,LabelledRow.mem]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext
    simp
  refine ⟨θ,fun _ => sum_nonneg fun A _ => by split <;> simp [hn],?_,ha,
    fun z => (same_weights _ M.loopless w θ z).mp ha⟩
  simpa [ht] using eq (fun _ => 1)

end FormalChemResearch.FancherHorowitz.FiniteGraph
