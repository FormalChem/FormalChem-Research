import Conjectures.FancherHorowitz.BipartiteGate2.FiniteCover3.Shift

/-!
Subtract a constant from each row to arrange opposite signs on the two
sides. Enlarge the zero graph one exit at a time until it is strongly
connected. On unwinding the recursion, subtract one exit penalty per step
from the common objective. This ensures that every optimizing family has
nonnegative energy for the given circulation.
-/

open Relation
namespace FancherHorowitz.BipartiteGate2.FiniteCover3
noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} {S : Finset (Fin N)}
    {q d : MatrixData N}

/-- Row translation changes each tree score by the sum of all translations
except the root's. The remaining constant telescopes against a flow. -/
private theorem normalize (hq : Flow G q) (S : Finset (Fin N)) (d : MatrixData N) :
    ∃ u, Signed G S u ∧ ∀ α : TreeFamily G, energy S u q α = energy S d q α := by
  have ex (x : Fin N) : ∃ v : ℝ, ∀ y,
      (x ∈ S → v ≤ d (x,y)) ∧ (x ∉ S → d (x,y) ≤ v) := by
    by_cases hx : x ∈ S
    · obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (fun y => d (x,y))
        ⟨x,Finset.mem_univ _⟩
      exact ⟨d (x,a),fun y => ⟨fun _ => ha y (Finset.mem_univ _),fun h => (h hx).elim⟩⟩
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun y => d (x,y))
      ⟨x,Finset.mem_univ _⟩
    exact ⟨d (x,a),fun y => ⟨fun h => (hx h).elim,fun _ => ha y (Finset.mem_univ _)⟩⟩
  choose t ht using ex
  let u : MatrixData N := fun e => d e - t e.1
  refine ⟨u,fun x y _ => ⟨fun hx => sub_nonneg.mpr ((ht x y).1 hx),
    fun hx => sub_nonpos.mpr ((ht x y).2 hx)⟩,fun α => ?_⟩
  have row (r) : G_factor u α r = G_factor d α r - ((∑ x, t x) - t r) := by
    simp only [G_factor_eq_cutTreeScore,cutTreeScore,u,Finset.sum_sub_distrib,
      Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    ring
  rw [← sub_eq_zero,energy,energy,← Finset.sum_sub_distrib,
    ← hq.telescopes (fun x => -cutIndicator S x * ∑ i, t i)]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [cost,row,u]
  ring

private theorem terminal (hq : Flow G q) (hd : Signed G S d)
    (hz : ∀ i j, ReflTransGen (ZeroGraph G d) i j) :
    ∃ w : MatrixData N, (∀ e, w e ≤ 0) ∧ (∀ x y, ZeroGraph G d x y → w (x,y) = 0) ∧
      ∀ α : TreeFamily G, Optimal α w → 0 ≤ energy S d q α := by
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
  apply Finset.sum_nonneg
  rintro ⟨x,y⟩ _
  by_cases he : G x y
  · apply mul_nonneg (hq.nonneg _)
    by_cases hx : x ∈ S
    · have h := (hd x y he).1 hx
      by_cases hy : y ∈ S <;> simp [cost,val,cutIndicator,hx,hy,h]
    · have h := (hd x y he).2 hx
      by_cases hy : y ∈ S <;> simp [cost,val,cutIndicator,hx,hy,h]
  · simp [hq.supported x y he]

/-- The recursive objective is nonpositive and free on all old zero arcs.
These two invariants allow an earlier sink to be tightened without
sacrificing optimality at any later stage. -/
private theorem objective (hconn : ∀ i j, ReflTransGen G i j)
    (hq : Flow G q) (hd : Signed G S d) :
    ∃ w : MatrixData N, (∀ e, w e ≤ 0) ∧ (∀ x y, ZeroGraph G d x y → w (x,y) = 0) ∧
      ∀ α : TreeFamily G, Optimal α w → 0 ≤ energy S d q α := by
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
      choose_shift hq hd (leaving_arc hc.ne hr (fun x => hconn x r))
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
      rw [energy_shift α htight t]
      exact add_nonneg (win α ho') ht

/-- The construction works for each separating circulation, including
circulations supported on a proper, disconnected subgraph. Arcs within
either side have zero cut coefficient, so they need no exclusion. -/
theorem mixed_of_connected [DecidableRel G] (S : Finset (Fin N))
    (hconn : ∀ i j, ReflTransGen G i j) (d : MatrixData N) :
    ∃ θ ψ, MixedBinaryCutPotential G S d θ ψ := by
  apply (mixed_iff_flow S d).mpr
  intro q hq
  obtain ⟨u,hu,he⟩ := normalize hq S d
  obtain ⟨w,_,_,win⟩ := objective hconn hq hu
  obtain ⟨α,ha,ho⟩ := lexicographic_dominance (trees_of_strongly_connected hconn) w 0 0
  exact ⟨α,ha,(he α) ▸ win α (fun r T => (ho r T).1)⟩

end
end FancherHorowitz.BipartiteGate2.FiniteCover3
