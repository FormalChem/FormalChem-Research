module

public import FormalChemResearch.Morse8GlobalMin.Full.Harmonics
public import FormalChemResearch.Morse8GlobalMin.Full.Joint

@[expose] public section


/-! Physical evaluation of a moment dual. All monomials are formed on a
single configuration before averaging. The residual has a separate
constant and integer coefficients on products of unit coordinates. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness
set_option maxHeartbeats 1200000

abbrev UnitCoordinates (z : Pair → ℝ) := ∀ e, 0 ≤ z e ∧ z e ≤ 1

theorem normalized_coord {a b q : ℝ} (h : a < b) (hq : a ≤ q ∧ q ≤ b) :
    0 ≤ (q-a)/(b-a) ∧ (q-a)/(b-a) ≤ 1 ∧
      q = (a+b)/2 + (b-a)/2*(2*((q-a)/(b-a))-1) := by
  refine ⟨div_nonneg (sub_nonneg.mpr hq.1) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (by linarith),?_⟩
  have hp := sub_pos.mpr h
  field_simp
  ring

noncomputable def monomial (z : Pair → ℝ) (m : List Pair) := (m.map z).prod

theorem monomial_unit {z : Pair → ℝ} (hz : UnitCoordinates z) (m : List Pair) :
    0 ≤ monomial z m ∧ monomial z m ≤ 1 := by
  induction m with
  | nil => simp [monomial]
  | cons e es ih =>
    exact ⟨mul_nonneg (hz e).1 ih.1,
      (mul_le_of_le_one_right (hz e).1 ih.2).trans (hz e).2⟩

theorem box_product {z : Pair → ℝ} (hz : UnitCoordinates z) (p n : List Pair) :
    0 ≤ monomial z p * monomial (fun e => 1-z e) n := by
  have hc : UnitCoordinates (fun e => 1-z e) := fun e =>
    ⟨sub_nonneg.mpr (hz e).2,sub_le_self _ (hz e).1⟩
  exact mul_nonneg (monomial_unit hz p).1 (monomial_unit hc n).1

structure MomentResidual where
  constant : ℤ
  entries : List (ℤ × List Pair)

def MomentResidual.floor (d : MomentResidual) :=
  d.constant + (d.entries.map fun c => min 0 c.1).sum

noncomputable def MomentResidual.eval (d : MomentResidual) (z : Pair → ℝ) :=
  (d.constant:ℝ) + (d.entries.map fun c => (c.1:ℝ)*monomial z c.2).sum

theorem leaf_residual (d : MomentResidual) {z : Pair → ℝ} (hz : UnitCoordinates z) :
    (d.floor:ℝ) ≤ d.eval z := by
  unfold MomentResidual.floor MomentResidual.eval
  rw [Int.cast_add]
  apply add_le_add_right
  induction d.entries with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Int.cast_add]
    refine add_le_add ?_ ih
    rw [Int.cast_min,Int.cast_zero]
    obtain ⟨hl,hu⟩ := monomial_unit hz e.2
    rcases le_total 0 (e.1:ℝ) with h|h
    · exact min_le_of_left_le (mul_nonneg h hl)
    · exact min_le_of_right_le (by simpa using mul_le_mul_of_nonpos_left hu h)

theorem residual_orbit (d : MomentResidual) {ι : Type} [Fintype ι] [Nonempty ι]
    (z : ι → Pair → ℝ) (hz : ∀ i, UnitCoordinates (z i)) :
    (d.floor:ℝ) ≤ (∑ i, d.eval (z i))/(Fintype.card ι:ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => leaf_residual d (hz i))

theorem localized_scalar {ι κ : Type} [Fintype ι] [Fintype κ]
    (factor : κ → ι → ℝ) (basis : ι → ℝ) {slack : ℝ} (hs : 0 ≤ slack) :
    0 ≤ slack*∑ i, ∑ j, (∑ k, factor k i*factor k j)*basis i*basis j := by
  refine mul_nonneg hs ?_
  have he (i j : ι) : (∑ k, factor k i*factor k j)*basis i*basis j =
      ∑ k, (factor k i*basis i)*(factor k j*basis j) := by
    rw [Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [he]
  conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun k _ => by
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    exact mul_self_nonneg _

theorem fragment_slack (X : Shape) (hu : E X ≤ target) (s : Finset (Fin 8))
    {L : ℝ} (hl : L ≤ retainedEnergy (MorseSeparationAndTransition.morsePair 3) X s)
    (f : Pair → ℝ) (hf : ∀ e ∈ incidentPairs s, f e ≤
        GeneralSoundnessKernel.pairEnergy (MorseSeparationAndTransition.morsePair 3) X e) :
    0 ≤ (target:ℝ)-L-∑ e ∈ incidentPairs s, f e := by
  have h : L + ∑ e ∈ incidentPairs s, f e ≤ E X :=
    (add_le_add hl (Finset.sum_le_sum hf)).trans_eq
      (Finset.sum_filter_add_sum_filter_not (unorderedPairs 8)
        (fun p => p.1 ∉ s ∧ p.2 ∉ s) _)
  linarith only [h,hu]

/-- The inherited table is expressed on the original squared distances.
Ordering constraints and stabilizer choices may change the representative. -/
structure Allowance where
  slack : ℝ
  cost : Pair → ℝ → ℝ

noncomputable def Allowance.total (b : Allowance) (X : Shape) :=
  ∑ e ∈ unorderedPairs 8, b.cost e (edgeValue X e)

def Allowance.valid (b : Allowance) (X : Shape) := b.total X ≤ b.slack

theorem parent_budget {X : Shape} {l : ℝ} (hu : E X ≤ target) (b : Allowance)
    (hs : b.slack = (target:ℝ)-l) (excess : Pair → ℝ)
    (hl : l + ∑ e ∈ unorderedPairs 8, excess e ≤ E X)
    (hc : ∀ e ∈ unorderedPairs 8, b.cost e (edgeValue X e) ≤ excess e) : b.valid X := by
  unfold Allowance.valid Allowance.total
  rw [hs]
  exact (Finset.sum_le_sum hc).trans (by linarith only [hl,hu])

theorem inherited_budget {X : Shape} (a b : Allowance) (ha : a.valid X) (hb : b.valid X) :
    (if a.slack < b.slack then a else b).valid X := by
  split <;> assumption

theorem priced_budget {X : Shape} {b : Allowance} (h : b.valid X)
    {w : ℝ} (hw : 0 ≤ w) : w*(b.total X-b.slack) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr h)

theorem orbit_cost {ι : Type} [Fintype ι] [Nonempty ι] (value : ι → ℝ)
    (floor : ℝ) (cost : ι → ℝ)
    (hc : ∀ i, cost i ≤ (value i-floor)/(Fintype.card ι:ℝ)) :
    floor + ∑ i, cost i ≤ (∑ i, value i)/(Fintype.card ι:ℝ) := by
  have hp : (0:ℝ) < Fintype.card ι := by positivity
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,le_div_iff₀ hp] at h
  rw [le_div_iff₀ hp]
  linarith only [h]

end Morse8
