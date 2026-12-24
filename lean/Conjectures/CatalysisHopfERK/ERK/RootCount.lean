import Conjectures.CatalysisHopfERK.ERK.IntervalMatrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Multiset.Fintype

namespace CatalysisHopfERK.ERK
open Matrix Polynomial Filter Topology
noncomputable section

def rightCount (p : ℂ[X]) := (p.roots.filter fun z => 0 < z.re).card

def IndexOne (A : Mat9 ℝ) : Prop :=
  rightCount (complexify A).charpoly = 1 ∧
  ∀ z ∈ (complexify A).charpoly.roots, z.re ≠ 0

private theorem enumerate (A : Mat9 ℂ) :
    ∃ r : Fin 9 → ℂ, A.charpoly = ∏ i, (X - C (r i)) := by
  classical
  have hc := splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly)
  let e : Fin 9 ≃ A.charpoly.roots := Fintype.equivOfCardEq
    (by rw [Multiset.card_coe, hc, charpoly_natDegree_eq_dim])
  refine ⟨fun i => (e i).1, ?_⟩
  rw [e.prod_comp (fun j => X - C j.1), Finset.prod_eq_multiset_prod,
    Multiset.map_univ _ (fun z => X - C z)]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq A.charpoly_monic hc).symm

private theorem factorRoots (r : Fin 9 → ℂ) :
    (∏ i, (X - C (r i))).roots = Finset.univ.val.map r := by
  rw [Finset.prod_eq_multiset_prod]
  simpa only [Multiset.map_map, Function.comp_def] using
    roots_multiset_prod_X_sub_C (Finset.univ.val.map r)

/-- Ordered factorizations form a compact space over the parameter interval.
The count is locally constant there and descends through the quotient projection. -/
theorem rightCount_path (A : unitInterval → Mat9 ℂ) (ha : Continuous A)
    (K : Set ℂ) (hk : IsCompact K)
    (hs : ∀ t, ∀ z ∈ (A t).charpoly.roots, z ∈ K ∧ z.re ≠ 0) :
    rightCount (A 1).charpoly = rightCount (A 0).charpoly := by
  let G : Set (unitInterval × (Fin 9 → ℂ)) :=
    {x | (A x.1).charpoly = ∏ i, (X - C (x.2 i))}
  have hg : IsClosed G := by
    have eq : G = ⋂ z : ℂ, {x | (scalar (Fin 9) z - A x.1).det = ∏ i, (z - x.2 i)} := by
      ext x
      simp only [G, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h z
        rw [← eval_charpoly, h, eval_prod]
        simp
      · intro h
        apply Polynomial.funext
        intro z
        simpa [eval_charpoly, eval_prod] using h z
    rw [eq]
    exact isClosed_iInter fun z => isClosed_eq
      (continuous_const.sub (ha.comp continuous_fst)).matrix_det (by fun_prop)
  have mem (x : G) (i : Fin 9) : x.val.2 i ∈ (A x.val.1).charpoly.roots := by
    rw [show (A x.val.1).charpoly = _ from x.property, factorRoots]
    exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  have : CompactSpace G := isCompact_iff_compactSpace.mp
    ((isCompact_univ.prod (isCompact_pi_infinite (fun _ : Fin 9 => hk))).of_isClosed_subset
      hg fun x hx => ⟨Set.mem_univ _, fun i => (hs _ _ (mem ⟨x,hx⟩ i)).1⟩)
  let π : G → unitInterval := fun x => x.val.1
  have hp : Continuous π := continuous_fst.comp continuous_subtype_val
  have hq := hp.isClosedMap.isQuotientMap hp (by
    intro t
    obtain ⟨r,hr⟩ := enumerate (A t)
    exact ⟨⟨(t,r),hr⟩,rfl⟩)
  let n := fun t => rightCount (A t).charpoly
  suffices IsLocallyConstant n from this.apply_eq_of_preconnectedSpace 1 0
  rw [IsLocallyConstant.iff_continuous, hq.continuous_iff, ← IsLocallyConstant.iff_continuous,
    IsLocallyConstant.iff_eventually_eq]
  intro x
  have signs : ∀ᶠ y : G in 𝓝 x, ∀ i, 0 < (y.val.2 i).re ↔ 0 < (x.val.2 i).re := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun y : G => (y.val.2 i).re) := by fun_prop
    rcases (hs _ _ (mem x i)).2.lt_or_gt with h | h
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact iff_of_false (not_lt_of_ge (le_of_lt hy)) (not_lt_of_ge h.le)
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact iff_of_true hy h
  filter_upwards [signs] with y hy
  change rightCount (A y.val.1).charpoly = rightCount (A x.val.1).charpoly
  unfold rightCount
  rw [show (A y.val.1).charpoly = _ from y.property,
    show (A x.val.1).charpoly = _ from x.property, factorRoots, factorRoots,
    Multiset.filter_map, Multiset.filter_map, Multiset.card_map, Multiset.card_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun i _ => hy i)


def separated (A : Mat9 ℝ) : Prop :=
  ∀ i, (if i = 0 then -A i i else A i i) + ∑ j ∈ Finset.univ.erase i, |A i j| < 0

theorem separated_index {A : Mat9 ℝ} (h : separated A) : IndexOne A := by
  let d : Fin 9 → ℂ := fun i => A i i
  let R := fun i => ∑ j ∈ Finset.univ.erase i, |A i j|
  let K := ⋃ i, Metric.closedBall (d i) (R i)
  have hk : IsCompact K := isCompact_iUnion fun i => isCompact_closedBall _ _
  let P : unitInterval → Mat9 ℂ := fun t =>
    Matrix.of fun i j => if i = j then d i else (t.val : ℂ) * A i j
  have hp : Continuous P := by
    apply continuous_matrix
    intro i j
    by_cases hij : i = j <;> simp only [P, of_apply, hij, ↓reduceIte] <;> fun_prop
  have h0 : P 0 = diagonal d := by
    ext i j
    simp [P, diagonal_apply]
  have h1 : P 1 = complexify A := by
    ext i j
    by_cases hij : i = j <;> simp [P, complexify, hij, d]
  have hs (t) (z) (hz : z ∈ (P t).charpoly.roots) : z ∈ K ∧ z.re ≠ 0 := by
    have he : Module.End.HasEigenvalue (P t).toLin' z := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin']
      exact (mem_roots (P t).charpoly_monic.ne_zero).mp hz
    obtain ⟨i,hi⟩ := eigenvalue_mem_ball he
    have hh : z ∈ Metric.closedBall (d i) (R i) := by
      rw [Metric.mem_closedBall, show P t i i = d i by simp [P]] at hi
      apply Metric.mem_closedBall.mpr
      refine hi.trans (Finset.sum_le_sum fun j hj => ?_)
      have hn := (Finset.mem_erase.mp hj).1.symm
      simp only [P, of_apply, ite_eq_right hn, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_left (abs_nonneg _) t.property.2
    refine ⟨Set.mem_iUnion.mpr ⟨i,hh⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hh
    have hl := (Complex.abs_re_le_norm (z - d i)).trans hh
    simp only [Complex.sub_re,d,Complex.ofReal_re] at hl
    have hr := h i
    change (if i = 0 then -A i i else A i i) + R i < 0 at hr
    split at hr <;> linarith [(abs_le.mp hl).1,(abs_le.mp hl).2]
  have hc := rightCount_path P hp K hk hs
  rw [h1,h0,charpoly_diagonal] at hc
  refine ⟨hc.trans ?_, fun z hz => (hs 1 z (h1.symm ▸ hz)).2⟩
  unfold rightCount
  rw [factorRoots, Multiset.filter_map, Multiset.card_map]
  have hf : Finset.univ.filter ((fun z : ℂ => 0 < z.re) ∘ d) = {0} := by
    ext i
    have hr := h i
    have hr0 : 0 ≤ ∑ j ∈ Finset.univ.erase i, |A i j| := by positivity
    by_cases hi : i = 0 <;> simp [hi,d] at hr hr0 ⊢ <;> linarith
  rw [← Finset.filter_val, hf]
  simp

end
end CatalysisHopfERK.ERK
