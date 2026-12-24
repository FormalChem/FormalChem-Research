import Conjectures.FancherHorowitz.BipartiteGate2.Bounded

/-! Exact alternatives for uniform real data. In the single-family test
one cycle can be chosen separately for each family. In the mixed test
the same circulation must separate all families. -/

open Function Relation
namespace FancherHorowitz.BipartiteGate2
noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop}

private theorem zero_hull_iff {ι κ : Type} [Finite ι] [Fintype κ] [DecidableEq κ]
    (v : ι → κ → ℝ) : 0 ∈ convexHull ℝ (Set.range v) ↔
      ∀ d : κ → ℝ, ∃ i, 0 ≤ ∑ j, v i j * d j := by
  constructor
  · intro hz d
    by_contra! h
    let L : (κ → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => ∑ i, x i * d i
        map_add' := by intros; simp [add_mul,Finset.sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc,Finset.mul_sum] }
    have hs : Set.range v ⊆ {x | L x < 0} := by
      rintro _ ⟨i,rfl⟩
      exact h i
    have hf : L 0 < 0 := convexHull_min hs (convex_halfSpace_lt L.isLinear 0) hz
    simp at hf
  · intro h
    by_contra hn
    obtain ⟨f,u,hu,hsep⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _) ((Set.finite_range v).isClosed_convexHull ℝ) hn
    obtain ⟨i,hi⟩ := h (fun j => -f (Pi.single j 1))
    have hp := hsep (v i) (subset_convexHull ℝ _ ⟨i,rfl⟩)
    rw [map_zero] at hu
    rw [functional_repr] at hp
    simp only [mul_neg,Finset.sum_neg_distrib] at hi
    have he : (∑ j, v i j * f (Pi.single j 1)) = ∑ j, f (Pi.single j 1) * v i j :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    linarith only [hu,hp,hi,he]

def cycleRow (S : Finset (Fin N)) (α : TreeFamily G) (C : SimpleDirectedCycle G) :
    MatrixData N := fun e => cycleSum C (cost S (Pi.single e 1) α)

theorem cycleRow_eval (S : Finset (Fin N)) (α : TreeFamily G) (C : SimpleDirectedCycle G)
    (d : MatrixData N) :
    cycleSum C (cost S d α) = ∑ e, cycleRow S α C e * d e := by
  let L : MatrixData N →ₗ[ℝ] ℝ :=
    { toFun := fun x => cycleSum C (cost S x α)
      map_add' := by
        intro x y
        simp only [cycleSum,cost,G_factor,Pi.add_apply,mul_add,
          Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro r x
        simp only [cycleSum,cost,G_factor,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [show (∑ i, M_mat α v.val i * (r * x i)) = r * ∑ i, M_mat α v.val i * x i from by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring]
        ring }
  exact functional_repr (LinearMap.toContinuousLinearMap L) d

/-- Exact finite cover criterion for any supplied list of families. The
list can be much smaller than the set of all dominant families. -/
theorem single_iff_cycle_hulls {ι : Type} [Finite ι]
    (S : Finset (Fin N)) (A : ι → TreeFamily G) :
    (∀ d : MatrixData N, ∃ i ψ, BinaryCutPotential G S d (A i) ψ) ↔
      ∀ C : ι → SimpleDirectedCycle G,
        0 ∈ convexHull ℝ (Set.range fun i => cycleRow S (A i) (C i)) := by
  constructor
  · intro h C
    apply (zero_hull_iff _).mpr
    intro d
    obtain ⟨i,ψ,hψ⟩ := h d
    refine ⟨i,?_⟩
    rw [← cycleRow_eval]
    exact cycleSum_nonneg (c := cost S d (A i)) (ψ := ψ) hψ (C i)
  · intro h d
    by_contra hn
    have bad (i : ι) : ∃ C : SimpleDirectedCycle G, cycleSum C (cost S d (A i)) < 0 := by
      by_contra! he
      obtain ⟨ψ,hψ⟩ := potential_iff.mpr he
      exact hn ⟨i,ψ,hψ⟩
    choose C hc using bad
    obtain ⟨i,hi⟩ := (zero_hull_iff _).mp (h C) d
    rw [← cycleRow_eval] at hi
    exact hi.not_gt (hc i)

def headRow (S : Finset (Fin N)) (q : MatrixData N) (α : TreeFamily G) : Fin N → ℝ :=
  fun i => energy S (headData (Pi.single i 1)) q α

theorem headRow_eval (S : Finset (Fin N)) (q : MatrixData N) (α : TreeFamily G)
    (h : Fin N → ℝ) : energy S (headData h) q α = ∑ i, headRow S q α i * h i := by
  let L : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => energy S (headData x) q α
      map_add' := by
        intro x y
        simp only [energy,cost,G_factor,headData,Pi.add_apply,mul_add,Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro r x
        simp only [energy,cost,G_factor,headData,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [show (∑ i, M_mat α e.1 i * (r * x i.2)) = r * ∑ i, M_mat α e.1 i * x i.2 from by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring]
        ring }
  exact functional_repr (LinearMap.toContinuousLinearMap L) h

theorem mixed_heads_iff_flow_hulls [DecidableRel G] (S : Finset (Fin N)) :
    (∀ h : Fin N → ℝ, ∃ θ ψ, MixedBinaryCutPotential G S (headData h) θ ψ) ↔
      ∀ q, Flow G q → 0 ∈ convexHull ℝ
        (Set.range fun α : {α // IsDominant G α} => headRow S q α.val) := by
  constructor
  · intro hh q hq
    apply (zero_hull_iff _).mpr
    intro h
    obtain ⟨α,ha,hα⟩ := (mixed_iff_flow S _).mp (hh h) q hq
    exact ⟨⟨α,ha⟩,by rwa [← headRow_eval]⟩
  · intro hf h
    apply (mixed_iff_flow S _).mpr
    intro q hq
    obtain ⟨α,ha⟩ := (zero_hull_iff _).mp (hf q hq) h
    exact ⟨α.val,α.property,by rwa [headRow_eval]⟩

end
end FancherHorowitz.BipartiteGate2
