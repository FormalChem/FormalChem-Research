module

public import FormalChemResearch.Morse8GlobalMin.Full.Marginal

@[expose] public section


/-! Assembly for a projected moment bound. The numerical premises are a
polynomial identity, one lower bound per marginal, and the certificates
for the nonnegative blocks. No feasibility statement for a lifted point
is required. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness
set_option maxHeartbeats 1500000

structure ForceTerms where
  n : ℕ
  projection : Fin 8 → Fin 8 → ℝ
  profile : Pair → ℝ
  radius : Pair → ℝ
  first : Fin n → Pair → ℝ
  constant : Fin n → Pair → ℝ
  neighbors : Fin n → Pair → Pair → ℝ

noncomputable def ForceTerms.price (q : ForceTerms) (X : Shape) (z : Pair → ℝ) :=
  let h := remainder X q.profile
  let x := fun e => 2*z e-1
  separatedProjection X q.projection q.profile q.radius x +
    (∑ k, covarianceRest h x (q.first k) (q.constant k) (q.neighbors k)) -
    errorCost h (fun e f => jointMatrix q.projection q.radius e f +
      ∑ k, crossMatrix (q.first k) (q.neighbors k) e f)

theorem ForceTerms.nonpos (q : ForceTerms) {m : ℕ} {X : Shape} (h : Physical m X)
    {z : Pair → ℝ} (hz : UnitCoordinates z) : q.price X z ≤ 0 := by
  apply joint_floor X h.free h.stationary
  intro e
  exact abs_le.mpr ⟨by linarith only [(hz e).1],by linarith only [(hz e).2]⟩

structure ProjectionDual where
  force : ForceTerms
  residual : MomentResidual
  denominator : ℕ
  virial : ℝ
  intercept : ℝ
  parent : Allowance
  multiplier : ℝ
  marginal : Pair → ℝ
  block : List ℝ

noncomputable def workSum (X : Shape) :=
  ∑ e ∈ unorderedPairs 8, gamma X e.1 e.2 * edgeValue X e

theorem work_zero {m : ℕ} {X : Shape} (h : Physical m X) : workSum X = 0 := by
  open MorseSeparationAndTransition in
    rw [← morse_stationary_virial_zero (by norm_num : (0:ℝ) < 3) X h.free h.stationary]
    refine Finset.sum_congr rfl fun e he => ?_
    have hp : 0 < sqDist X e.1 e.2 := h.free _ _ (ne_of_lt (Finset.mem_filter.mp he).2)
    have hr := Real.sqrt_pos_of_pos hp
    unfold gamma morseGamma morseDistance edgeValue
    field_simp
    rw [Real.sq_sqrt hp.le]

noncomputable def ProjectionDual.lower (d : ProjectionDual) (l : Pair → ℝ) :=
  d.intercept + (∑ e ∈ unorderedPairs 8, l e) +
    (d.residual.floor:ℝ)/d.denominator - d.multiplier*d.parent.slack

def ProjectionDual.identity (d : ProjectionDual) (X : Shape) (z : Pair → ℝ) :=
  d.intercept + (∑ e ∈ unorderedPairs 8, d.marginal e) +
      d.residual.eval z/d.denominator =
    E X + d.virial*workSum X + d.force.price X z - d.block.sum +
      d.multiplier*d.parent.total X

theorem projected_dual_bound (d : ProjectionDual) {m : ℕ} {X : Shape} (h : Physical m X)
    {z : Pair → ℝ} (hz : UnitCoordinates z)
    (hd : 0 < d.denominator) (hw : 0 ≤ d.multiplier) (hb : d.parent.valid X)
    (hs : ∀ a ∈ d.block, 0 ≤ a) (he : d.identity X z)
    (l cost : Pair → ℝ) (hl : ∀ e ∈ unorderedPairs 8, l e + cost e ≤ d.marginal e) :
    d.lower l + ∑ e ∈ unorderedPairs 8, cost e ≤ E X := by
  have hr := div_le_div_of_nonneg_right (leaf_residual d.residual hz)
    (show (0:ℝ) ≤ d.denominator by exact_mod_cast hd.le)
  have hm := Finset.sum_le_sum hl
  rw [Finset.sum_add_distrib] at hm
  unfold ProjectionDual.identity at he
  rw [work_zero h,mul_zero,add_zero] at he
  unfold ProjectionDual.lower
  linarith only [hr,hm,he,priced_budget hb hw,List.sum_nonneg hs,d.force.nonpos h hz]

theorem projected_parent (d : ProjectionDual) {m : ℕ} {X : Shape} (h : Physical m X)
    {z : Pair → ℝ} (hz : UnitCoordinates z)
    (hd : 0 < d.denominator) (hw : 0 ≤ d.multiplier) (hb : d.parent.valid X)
    (hs : ∀ a ∈ d.block, 0 ≤ a) (he : d.identity X z)
    (l cost : Pair → ℝ) (hl : ∀ e ∈ unorderedPairs 8, l e + cost e ≤ d.marginal e)
    (next : Allowance) (heq : next.slack = (target:ℝ)-d.lower l)
    (hc : ∀ e ∈ unorderedPairs 8, next.cost e (edgeValue X e) ≤ cost e) :
    next.valid X :=
  parent_budget h.cap next heq cost (projected_dual_bound d h hz hd hw hb hs he l cost hl) hc

def LeafProof (X : Shape) (floor : ℚ) : Prop :=
  ∃ (d : ProjectionDual) (z l : Pair → ℝ), UnitCoordinates z ∧
    0 < d.denominator ∧ 0 ≤ d.multiplier ∧ d.parent.valid X ∧
    (∀ a ∈ d.block, 0 ≤ a) ∧ d.identity X z ∧
    (∀ e ∈ unorderedPairs 8, l e ≤ d.marginal e) ∧ (floor:ℝ) ≤ d.lower l

theorem leaf_physical {X : Shape} {m : ℕ} (h : Physical m X) {v : ℚ} (ok : LeafProof X v) :
    (v:ℝ) ≤ E X := by
  obtain ⟨d,z,l,hz,hd,hw,hb,hs,he,hl,hv⟩ := ok
  refine hv.trans ?_
  simpa only [Finset.sum_const_zero,add_zero] using
    projected_dual_bound d h hz hd hw hb hs he l (fun _ => 0) (by simpa only [add_zero])

def PhysicalLeaves (m : ℕ) (t : Projected) : Prop :=
  ∀ X, Physical m X → ∀ i Y v, Route m t ∅ 0 X i Y v → Physical m Y →
    ∃ q, v = some q ∧ LeafProof Y q

theorem physical_exclusion {m : ℕ} (t : Projected) (hc : t.check = true)
    (leaves : PhysicalLeaves m t) (X : Shape) (h : Physical m X) : False := by
  obtain ⟨i,Y,v,hr,hy,_,ht⟩ := physical_route h t hc ∅ 0
  obtain ⟨q,hv,hok⟩ := leaves X h i Y v hr hy
  exact (not_lt_of_ge ((leaf_physical hy hok).trans hy.cap)) (Rat.cast_lt.mpr (ht q hv))

end Morse8
