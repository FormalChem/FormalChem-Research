import Conjectures.FancherHorowitz.AllNConjectureC.LevelShift

/-! The sink induction of FiniteCover3.Potential with cycle-wise signs. -/

open Relation Finset
namespace FancherHorowitz.AllNConjectureC
open BipartiteGate2 BipartiteGate2.FiniteCover3 FixedWDAndSI1
noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} {v : Fin N → ℝ}
    {d : MatrixData N} {q : Fin N → Fin N → ℝ}

private theorem terminal (hq : Circulation G q) (hd : CycleAligned G v d)
    (hz : ∀ i j, ReflTransGen (ZeroGraph G d) i j) :
    ∃ w : MatrixData N, (∀ e, w e ≤ 0) ∧ (∀ x y, ZeroGraph G d x y → w (x,y) = 0) ∧
      ∀ α : TreeFamily G, Optimal α w → 0 ≤ circulationEnergy q v d α := by
  let w : MatrixData N := fun e => if d e = 0 then 0 else -1
  have nn (e) : w e ≤ 0 := by unfold w; split <;> norm_num
  have zero (x y) (he : ZeroGraph G d x y) : w (x,y) = 0 := ite_eq_left he.2
  refine ⟨w,nn,zero,fun α ho => ?_⟩
  have val (r) : G_factor d α r = 0 := by
    obtain ⟨U⟩ := trees_of_strongly_connected hz r
    let T : RootedTree G r := ⟨U.parent,U.root_fixed,fun x hx =>
      (U.valid_edge x hx).1,U.reaches_root⟩
    have he : cutTreeScore T w = 0 :=
      Finset.sum_eq_zero fun x hx => zero _ _ (U.valid_edge x (Finset.mem_erase.mp hx).1)
    have hn (x) (_ : x ∈ Finset.univ.erase r) : w (x,(α r).parent x) ≤ 0 := nn _
    have eq : cutTreeScore (α r) w = 0 :=
      le_antisymm (Finset.sum_nonpos hn) (he ▸ ho r T)
    rw [G_factor_eq_cutTreeScore]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hw := (Finset.sum_eq_zero_iff_of_nonpos hn).mp eq x hx
    by_contra h
    simp [w,h] at hw
  unfold circulationEnergy
  apply circulation_sum_nonneg_of_cycles G _ _ hq.nonneg hq.support hq.balance
  intro C
  refine Finset.sum_nonneg fun i _ => ?_
  rw [val,zero_add]
  exact hd C i (C.next i)

/-- The recursive objective is nonpositive and free on all old zero arcs.
These two invariants allow an earlier sink to be tightened without
sacrificing optimality at any later stage. -/
private theorem objective (hconn : ∀ i j, ReflTransGen G i j)
    (hq : Circulation G q) (hd : CycleAligned G v d) :
    ∃ w : MatrixData N, (∀ e, w e ≤ 0) ∧ (∀ x y, ZeroGraph G d x y → w (x,y) = 0) ∧
      ∀ α : TreeFamily G, Optimal α w → 0 ≤ circulationEnergy q v d α := by
  classical
  let nz (u : MatrixData N) := Finset.univ.filter fun e : Fin N × Fin N =>
    G e.1 e.2 ∧ u e ≠ 0
  generalize hk : (nz d).card = k
  induction k using Nat.strong_induction_on generalizing d with
  | ind k ih =>
    by_cases hz : ∀ i j, ReflTransGen (ZeroGraph G d) i j
    · exact terminal hq hd hz
    obtain ⟨C,hc,r,hr⟩ := exists_sink hz
    obtain ⟨t,ht,hs,a,ha,b,hb,he⟩ :=
      aligned_step hq hd hc (leaving_arc hc.ne hr (fun x => hconn x r))
    let u := d - t • exitArc C
    have lt : (nz u).card < k := by
      rw [← hk]
      apply Finset.card_lt_card
      have sub : nz u ⊆ nz d := by
        intro e hm
        obtain ⟨h,hg',hne⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨h,hg',fun h0 =>
          hne (hc.preserve t _ _ ⟨hg',h0⟩).2⟩
      apply (Finset.ssubset_iff_of_subset sub).mpr
      refine ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.1,
        fun h => hb (hc.closed a ha b ⟨he.1,h⟩)⟩,?_⟩
      exact fun hm => (Finset.mem_filter.mp hm).2.2 he.2
    obtain ⟨w,hn,hw,win⟩ := ih _ lt hs rfl
    refine ⟨w - exitArc C,fun e => sub_nonpos.mpr ((hn e).trans ?_),?_,?_⟩
    · change 0 ≤ exitArc C e
      unfold exitArc
      split <;> norm_num
    · intro x y h
      have no : ¬ (x ∈ C ∧ y ∉ C) := fun p => p.2 (hc.closed x p.1 y h)
      simp [hw x y (hc.preserve t x y h),exitArc,no]
    · intro α ho
      obtain ⟨ho',htight⟩ := hc.penalty (fun _ _ h => h.1) hn
        (fun x y h => hw x y (hc.preserve t x y h)) ho
      rw [shift_identity htight t]
      exact add_nonneg (win α ho') ht

/-- Row translations cancel at every circulation, including boundary points. -/
theorem translate_energy (hq : Circulation G q) (v t : Fin N → ℝ) (d : MatrixData N)
    (α : TreeFamily G) :
    circulationEnergy q v (fun e => d e - t e.1) α = circulationEnergy q v d α := by
  have row (r) : G_factor (fun e => d e - t e.1) α r =
      G_factor d α r - ((∑ x, t x) - t r) := by
    simp only [G_factor_eq_cutTreeScore,cutTreeScore,sum_sub_distrib,
      sum_erase_eq_sub (mem_univ _)]
    ring
  have flow : Flow G (fun e => q e.1 e.2) :=
    ⟨fun _ => hq.nonneg _ _,hq.support,hq.balance⟩
  have hzero := flow.telescopes (fun i => -v i * ∑ x, t x)
  rw [Fintype.sum_prod_type] at hzero
  rw [← sub_eq_zero,circulationEnergy,circulationEnergy,← sum_sub_distrib,← hzero]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun b _ => by rw [row]; ring

theorem adaptive_of_aligned [DecidableRel G] (hc : ∀ i j, ReflTransGen G i j)
    (t : Fin N → ℝ) (hd : CycleAligned G v (fun e => d e - t e.1)) :
    AdaptiveBound G v d := by
  intro q hq
  obtain ⟨w,_,_,win⟩ := objective hc hq.1 hd
  obtain ⟨α,hu,ho⟩ := lexicographic_dominance (trees_of_strongly_connected hc) w 0 0
  exact ⟨α,isDominant_implies_unique hu,by
    rw [← translate_energy hq.1 v t d α]
    exact win α fun r T => (ho r T).1⟩

/-- Interior levels may be arbitrary on rows that are constant on graph arcs.
A varying row need only be extremal on the cycles through its tail. -/
theorem adaptive_of_cycle_extrema [DecidableRel G] (hc : ∀ i j, ReflTransGen G i j)
    (hd : ∀ a, (∃ k, ∀ b, G a b → d (a,b) = k) ∨
      (∀ C : SimpleDirectedCycle G, a ∈ C.vertices → ∀ j ∈ C.vertices, v j ≤ v a) ∨
      (∀ C : SimpleDirectedCycle G, a ∈ C.vertices → ∀ j ∈ C.vertices, v a ≤ v j)) :
    AdaptiveBound G v d := by
  have ex (a) : ∃ t : ℝ, ∀ C : SimpleDirectedCycle G, a ∈ C.vertices →
      ∀ j ∈ C.vertices, ∀ b, G a b → 0 ≤ (v a - v j) * (d (a,b) - t) := by
    rcases hd a with ⟨k,h⟩|h|h
    · exact ⟨k,fun _ _ _ _ b hb => by simp [h b hb]⟩
    · obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => d (a,i)) ⟨a,mem_univ _⟩
      exact ⟨d (a,i),fun C ha j hj b _ => mul_nonneg (sub_nonneg.mpr (h C ha j hj))
        (sub_nonneg.mpr (hi b (mem_univ _)))⟩
    · obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => d (a,i)) ⟨a,mem_univ _⟩
      exact ⟨d (a,i),fun C ha j hj b _ => mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (h C ha j hj)) (sub_nonpos.mpr (hi b (mem_univ _)))⟩
  choose t ht using ex
  exact adaptive_of_aligned hc t fun C i j =>
    ht i C i.property j j.property (C.next i) (C.edge i)

end
end FancherHorowitz.AllNConjectureC
