module

public import FormalChemResearch.FancherHorowitz.Cycles
public import FormalChemResearch.FancherHorowitz.SI1

@[expose] public section
namespace FormalChemResearch.FancherHorowitz
open Chemlib.Foundations.MatrixTree Finset Matrix
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype E] [Fintype V] (G : Graph V E)

theorem exists_unique_maximizer (hs : Strong G) (w : E → ℝ) :
    ∃ A : Family G, ∀ r T, Tree G r T → cost w T ≤ cost w (A.val r) := by
  obtain ⟨A,h⟩ := unique_optimum G hs (-w)
  exact ⟨A,fun r T ht => by simpa [cost] using (h r).2 T ht⟩

theorem uniqueFamilies_finite_nonempty (hs : Strong G) :
    (Set.univ : Set (Family G)).Finite ∧ Nonempty (Family G) :=
  ⟨Set.finite_univ,⟨(exists_unique_maximizer G hs 0).choose⟩⟩

def cycleRay (S : Finset E) (t : ℝ) := fun e => if e ∈ S then t else 0

theorem exists_zero_energy_on_cycle (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    {S : Finset E} (hc : Cycle G S) :
    ∃ A : Family G, Dominant G A.val ∧ ∀ (t : ℝ) (v : V → ℝ) (d : E → ℝ),
      energy G (cycleRay S t) v d A.val = 0 := by
  obtain ⟨x,hx⟩ := hc.nonempty
  let B := S.image G.tail
  obtain ⟨T,_,ht⟩ := prune G (drains_univ G hs (G.tail x))
  let U := S ∪ T.filter fun e => G.tail e ∉ B
  have sub : S ⊆ U := subset_union_left
  have inj : Set.InjOn G.tail ↑U := by
    intro a ha b hb eq
    rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with k|k
    · exact hc.tails h k eq
    · exact ((mem_filter.mp k).2 (eq ▸ (show G.tail a ∈ B from mem_image_of_mem _ h))).elim
    · exact ((mem_filter.mp h).2 (eq.symm ▸ (show G.tail b ∈ B from mem_image_of_mem _ k))).elim
    exact (tree_rows G hl ht _).2 _ (mem_filter.mp h).1 eq _ (mem_filter.mp k).1 rfl
  have drain (e) (he : e ∈ S) : Drains G (G.tail e) U := by
    intro C hn hout
    by_contra! hn'
    have closed (f) (hf : f ∈ U) (h : G.tail f ∈ C) : G.head f ∈ C := hn' f hf h
    have hit : ∃ i ∈ B, i ∈ C := by
      by_contra! h
      obtain ⟨f,hf,hi,hj⟩ := ht.1 C hn (h _ (mem_image_of_mem _ hx))
      exact hj (closed f (mem_union_right _ (mem_filter.mpr ⟨hf,fun k => h _ k hi⟩)) hi)
    obtain ⟨i,hi,hi'⟩ := hit
    have eq := hc.connected (B.filter (· ∈ C)) ⟨i,mem_filter.mpr ⟨hi,hi'⟩⟩
      (filter_subset _ _) (fun f hf h => mem_filter.mpr ⟨by
        unfold B; rw [hc.same]; exact mem_image_of_mem _ hf,closed f (sub hf) (mem_filter.mp h).2⟩)
    exact hout (mem_filter.mp (eq.symm ▸ mem_image_of_mem G.tail he :
      G.tail e ∈ B.filter (· ∈ C))).2
  let w := fun e => if e ∈ U then (0 : ℝ) else 1
  obtain ⟨A,ha⟩ := unique_optimum G hs w
  refine ⟨A,(all_n_si1 G hl _).mp A.property,fun t v d => ?_⟩
  have eq (e) (he : e ∈ S) : factors A.val d (G.tail e) + d e = cost d U := by
    let r := G.tail e
    obtain ⟨Z,hz,hz'⟩ := prune G (drain e he)
    have z : cost w Z = 0 := sum_eq_zero fun f hf => ite_eq_left (hz hf)
    have hsub : A.val r ⊆ U := by
      intro f hf
      have le := (single_le_sum (f := w) (fun _ _ => by unfold w; split <;> norm_num) hf).trans
        ((ha r).2 _ hz' |>.trans z.le)
      by_contra h
      norm_num [w,h] at le
    have hset : insert e (A.val r) = U := by
      refine Subset.antisymm (insert_subset (sub he) hsub) ?_
      intro f hf
      by_cases h : G.tail f = r
      · exact mem_insert.mpr (Or.inl (inj hf (sub he) h))
      obtain ⟨g,hg,hgf,_⟩ := (ha r).1.1 {G.tail f} (Set.singleton_nonempty _) (Ne.symm h)
      exact mem_insert_of_mem ((inj (hsub hg) hf hgf) ▸ hg)
    have hn : e ∉ A.val r := fun h => (tree_rows G hl (ha r).1 _).1 _ h rfl rfl
    rw [← hset,cost,sum_insert hn,add_comm]
    rfl
  simp only [energy,dotProduct,cycleRay,ite_mul,zero_mul,← sum_filter]
  rw [show univ.filter (fun e => e ∈ S) = S by ext; simp]
  simp only [gap]
  rw [← mul_sum, sum_congr rfl (fun e he => congrArg (dropAcross G v e * ·) (eq e he)),
    ← sum_mul,cycle_telescope G hc,zero_mul,mul_zero]
end

end FormalChemResearch.FancherHorowitz
