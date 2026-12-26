module

public import FormalChemResearch.Morse8GlobalMin.Full.QuadraticCurve
public import FormalChemResearch.Morse8GlobalMin.Full.GramStress

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 1800000

variable {N : ℕ}

structure QuadProof (N : ℕ) where
  matrix : ProjectedMatrix N
  vectors : Family N
  lower : EdgePair N → ℤ

def QuadProof.curve (d : QuadProof N) (e : EdgePair N) : QuadCurve :=
  let c := d.matrix.marginal e
  ⟨crossTerm d.vectors e-2*c.q,-c.qq,-2*c.g,-c.gg,-2*c.gq⟩

def QuadProof.bound (d : QuadProof N) : ℚ :=
  ((∑ e ∈ unorderedPairs N, d.lower e : ℤ) - d.matrix.constant - 110000000 : ℤ) / (unitZ:ℚ)

def QuadProof.valid (d : QuadProof N) (b : ℚ) : Bool :=
  balanced d.vectors && decide (b < d.bound)

noncomputable def QuadProof.covers (d : QuadProof N) (box : EdgePair N → Fixed) (trees : EdgePair N → Cut) :=
  decide (∀ e ∈ unorderedPairs N,
    (box e).lo ≥ 0 ∧ (box e).hi ≤ 2700000000000 ∧
    (trees e).valid (fun r => (d.curve e).check (d.lower e) r.r) ⟨box e,fixed 0,fixed 0⟩ = true)

noncomputable def QuadProof.total (d : QuadProof N) (X : Config 3 N) :=
  ∑ e ∈ unorderedPairs N, (d.curve e).eval (morseDistance X e.1 e.2)

theorem QuadProof.evaluate (d : QuadProof N) (X : Config 3 N) :
    (unitZ:ℝ)*d.total X =
    (unitZ:ℝ)*morseEnergy 3 3 N X +
      (∑ e ∈ unorderedPairs N, (crossTerm d.vectors e:ℝ)*sqDist X e.1 e.2) -
      ∑ e ∈ unorderedPairs N, (d.matrix.marginal e).eval (sqDist X e.1 e.2) (gamma X e.1 e.2) := by
  unfold QuadProof.total morseEnergy energy
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [QuadCurve.eval,← pow_two,dist_sq]
  simp only [curve,MarginalCoeffs.eval,gamma,
    fp,unitZ,GeneralSoundnessKernel.pairEnergy,morseDistance]
  push_cast
  ring

theorem QuadProof.local_bounds (d : QuadProof N) {box : EdgePair N → Fixed} {trees : EdgePair N → Cut}
    (hc : d.covers box trees = true)
    (X : Config 3 N) (hx : ∀ e ∈ unorderedPairs N, (box e).has (morseDistance X e.1 e.2))
    (e : EdgePair N) (he : e ∈ unorderedPairs N) :
    fp (d.lower e) ≤ (d.curve e).eval (morseDistance X e.1 e.2) ∧
      |sqDist X e.1 e.2| ≤ 8 ∧ |gamma X e.1 e.2| ≤ 8 := by
  obtain ⟨_,hh,h⟩ := of_decide_eq_true hc e he
  have h₀ : (fixed 0).has 0 := by simp [Fixed.has,fixed,fp]
  obtain ⟨b,hb,hr,_,_⟩ := Cut.covers _ h _ 0 0 ⟨hx e he,h₀,h₀⟩
  obtain ⟨hl,hg⟩ := (d.curve e).sound hb hr
  have ha : morseDistance X e.1 e.2 ≤ 27/10 := (hx e he).2.trans
    ((fp_mono hh).trans (by norm_num [fp,unitZ]))
  refine ⟨hl,?_,hg⟩
  rw [← dist_sq,abs_of_nonneg (sq_nonneg _)]
  linarith only [pow_le_pow_left₀ (show 0 ≤ morseDistance X e.1 e.2 from Real.sqrt_nonneg _) ha 2]

theorem QuadProof.matrix_bound (d : QuadProof N) (hm : d.matrix.ok = true)
    (hv : balanced d.vectors = true)
    (X : Config 3 N) (hf : CollisionFree X) (hs : Stationary (morseEnergy 3 3 N) X)
    (hb : ∀ e ∈ unorderedPairs N, |sqDist X e.1 e.2| ≤ 8 ∧ |gamma X e.1 e.2| ≤ 8) :
    d.total X - fp (d.matrix.constant+110000000) ≤ morseEnergy 3 3 N X := by
  have h := projected_form _ hm X hf hs hb
  apply le_of_mul_le_mul_left _ (by norm_num [unitZ] : (0:ℝ) < unitZ)
  rw [mul_sub,d.evaluate,fp,mul_div_cancel₀ _ (show (unitZ:ℝ) ≠ 0 by norm_num [unitZ])]
  push_cast
  linarith only [h,cross_nonpos X d.vectors hv]

theorem QuadProof.bound_eq (d : QuadProof N) :
    (d.bound:ℝ) = (∑ e ∈ unorderedPairs N, fp (d.lower e)) - fp (d.matrix.constant+110000000) := by
  unfold bound fp
  push_cast
  rw [← Finset.sum_div]
  ring

theorem QuadProof.sound (d : QuadProof N) {box : EdgePair N → Fixed} {trees : EdgePair N → Cut}
    (hm : d.matrix.ok = true) (hc : d.covers box trees = true) {b : ℚ} (hv : d.valid b = true)
    (X : Config 3 N) (hf : CollisionFree X) (hs : Stationary (morseEnergy 3 3 N) X)
    (hx : ∀ e ∈ unorderedPairs N, (box e).has (morseDistance X e.1 e.2)) :
    (b:ℝ) < morseEnergy 3 3 N X := by
  obtain ⟨hb,hl⟩ := Bool.and_eq_true_iff.mp hv
  have h := d.local_bounds hc X hx
  refine (Rat.cast_lt.mpr (of_decide_eq_true hl)).trans_le (le_trans ?_
    (d.matrix_bound hm hb X hf hs (fun e he => (h e he).2)))
  rw [d.bound_eq]
  exact sub_le_sub (Finset.sum_le_sum fun e he => (h e he).1) le_rfl

end Morse8
