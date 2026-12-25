module

public import FormalChemResearch.Morse8GlobalMin.Full.ProjectedDual
public import FormalChemResearch.Morse8GlobalMin.Full.PhysicalBox

@[expose] public section


/-! Evaluation of the force part of the colored archive before orbit averaging.
Factors are stored only on the representative edge specified in the receipt.
The joint remainder is taken after adding the covariance cross terms. -/

namespace Morse8
open GeneralSoundnessKernel
set_option maxHeartbeats 1500000

structure ArchivedForce where
  scale : ℕ
  virial : ℤ
  weights : Fin 8 → Fin 8 → ℤ
  support : Pair → ℚ × ℚ
  profile : Pair → List ℚ
  factors : Pair → List (List ℤ)
  neighbors : Pair → List ℕ
  count : ℕ

def ArchivedForce.valid (a : ArchivedForce) (b : Box) : Bool :=
  decide (0 < a.scale ∧ ∀ e ∈ unorderedPairs 8, (a.support e).1 < (a.support e).2 ∧
    (a.support e).1 ≤ (b e).1 ∧ (b e).2 ≤ (a.support e).2 ∧
    (a.profile e).length = 4 ∧ (a.factors e).length ≤ a.count ∧
    (a.neighbors e).Nodup ∧ (∀ j ∈ a.neighbors e, j < 28 ∧ j ≠ edgeIndex e) ∧
    ∀ v ∈ a.factors e, v.length = (a.neighbors e).length+2)

noncomputable def ArchivedForce.normal (a : ArchivedForce) (X : Shape) (e : Pair) : ℝ :=
  if e ∈ unorderedPairs 8 then
    (edgeValue X e-(a.support e).1)/((a.support e).2-(a.support e).1) else 0

noncomputable def ArchivedForce.factor (a : ArchivedForce) (k : Fin a.count)
    (e : Pair) (i : ℕ) : ℝ := (((a.factors e).getD k.val []).getD i 0:ℝ) / a.scale

noncomputable def ArchivedForce.terms (a : ArchivedForce) (z : Pair → ℝ) : ForceTerms where
  n := a.count
  projection i j := (a.weights i j:ℝ)/a.scale
  profile e := (a.profile e).foldr (fun c y => (c:ℝ)+z e*y) 0
  radius e := ((a.support e).2-(a.support e).1:ℚ)/2
  first k e := a.factor k e 0
  constant k e := a.factor k e 1
  neighbors k e f := if f ∈ unorderedPairs 8 then
    a.factor k e (2+(a.neighbors e).idxOf (edgeIndex f)) else 0

theorem ArchivedForce.physical (a : ArchivedForce) {b : Box} (hv : a.valid b = true)
    {m : ℕ} {X : Shape} (h : Physical m X) (hb : onSupport b X) :
    UnitCoordinates (a.normal X) ∧
    (∀ e ∈ unorderedPairs 8, edgeValue X e =
      (((a.support e).1:ℝ)+(a.support e).2)/2 +
      (a.terms (a.normal X)).radius e * (2*a.normal X e-1)) ∧
    E X + (a.virial:ℝ)/a.scale * workSum X +
      (a.terms (a.normal X)).price X (a.normal X) ≤ E X := by
  have hn (e : Pair) (he : e ∈ unorderedPairs 8) :
      0 ≤ a.normal X e ∧ a.normal X e ≤ 1 ∧ edgeValue X e =
      (((a.support e).1:ℝ)+(a.support e).2)/2 +
      (a.terms (a.normal X)).radius e * (2*a.normal X e-1) := by
    obtain ⟨hd,hl,hu,_⟩ := (of_decide_eq_true hv).2 e he
    have hx := normalized_coord ((Rat.cast_lt (K := ℝ)).mpr hd)
      ⟨(Rat.cast_le.mpr hl).trans (hb e he).1,(hb e he).2.trans (Rat.cast_le.mpr hu)⟩
    simpa only [normal,he,ite_true,terms,Rat.cast_sub] using hx
  have hz : UnitCoordinates (a.normal X) := by
    intro e
    by_cases he : e ∈ unorderedPairs 8
    · exact ⟨(hn e he).1,(hn e he).2.1⟩
    · simp [normal,he]
  refine ⟨hz,fun e he => (hn e he).2.2,?_⟩
  rw [work_zero h,mul_zero,add_zero]
  exact add_le_of_nonpos_right (ForceTerms.nonpos _ h hz)

end Morse8
