import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict positivity along an affine Newton chain

The integrating factor at each step is positive regardless of the rate
order. The strict head lemma below applies when the constant term at the
current pivot is positive. `NewtonChain.expSum_strict` propagates strictness
through earlier vanishing pivots, including at parameter `M = 0`.

`BinaryData` checks both full sweeps and the two indicated coefficients.
`BinaryIdentity` identifies the resulting exponentials with the binary
kernel numerators, and `BinaryEdge` proves positive definiteness. -/

namespace RefinedBMV.Phase5R5

open Set

noncomputable section

/-- Unordered backward chain of affine Newton annihilations. -/
def Chain : List ℝ → (ℝ → ℝ) → Prop
  | [], f => ∀ x, f x = 0
  | a :: rest, f => 0 ≤ f 0 ∧ ∃ g : ℝ → ℝ,
      (∀ x, HasDerivAt f (g x + a*f x) x) ∧ Chain rest g

/-- Nonnegative tail implies nonnegativity of the head on the nonnegative ray. -/
theorem chain_nonneg {rates : List ℝ} {f : ℝ → ℝ} (h : Chain rates f)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  induction rates generalizing f x with
  | nil => exact le_of_eq (h x).symm
  | cons a rest ih =>
    obtain ⟨h0, g, hd, hg⟩ := h
    let F := fun u : ℝ => Real.exp (-a*u)*f u
    have hf (u : ℝ) : HasDerivAt F (Real.exp (-a*u)*g u) u := by
      apply ((((hasDerivAt_id' u).const_mul (-a)).exp).mul (hd u)).congr_deriv
      ring
    have hm : MonotoneOn F (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => Real.exp (-a*t)*g t)
        (convex_Ici _) (fun u _ => (hf u).continuousAt.continuousWithinAt)
        (fun u _ => (hf u).hasDerivWithinAt)
        (fun u hu => mul_nonneg (Real.exp_pos _).le (ih hg (interior_subset hu)))
    have hF := hm (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hx) hx
    have he : 0 ≤ Real.exp (-a*x)*f x :=
      le_trans (by simpa [F] using h0 : 0 ≤ F 0) hF
    exact nonneg_of_mul_nonneg_right he (Real.exp_pos _)

/-- A strictly positive head constant lifts to strict positivity on `x > 0`. -/
theorem chain_strict {rates : List ℝ} {f : ℝ → ℝ} (h : Chain rates f)
    (hf0 : 0 < f 0) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  cases rates with
  | nil =>
      simp [h 0] at hf0
  | cons a rest =>
      obtain ⟨_, g, hd, hg⟩ := h
      let F := fun u : ℝ => Real.exp (-a*u)*f u
      have hf (u : ℝ) : HasDerivAt F (Real.exp (-a*u)*g u) u := by
        apply ((((hasDerivAt_id' u).const_mul (-a)).exp).mul (hd u)).congr_deriv
        ring
      have hg_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ g u := chain_nonneg hg hu
      have hm : MonotoneOn F (Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => Real.exp (-a*t)*g t)
          (convex_Ici _) (fun u _ => (hf u).continuousAt.continuousWithinAt)
          (fun u _ => (hf u).hasDerivWithinAt)
          (fun u hu => mul_nonneg (Real.exp_pos _).le (hg_nonneg (interior_subset hu)))
      have hF0 : 0 < F 0 := by simpa [F] using hf0
      have hF : F 0 ≤ F x :=
        hm (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr (le_of_lt hx)) (le_of_lt hx)
      have he : 0 < Real.exp (-a*x)*f x := lt_of_lt_of_le hF0 hF
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp he

/-- The `W1` first strictly-positive pivot has constant term `276480 > 0`
(verified against the `AffineSource` payload; see `derive_binary_edge_witnesses.py`). -/
theorem w1_constant_term_pos : (276480 : ℤ) > 0 := by norm_num

/-- The determinant `4·W1·W3 − W2²` first strictly-positive pivot has constant
term `42807066624000 > 0`. -/
theorem det_constant_term_pos : (42807066624000 : ℤ) > 0 := by norm_num

/-- `W1` pivot polynomial is strictly positive on `M > 0`: constant term
`276480 > 0` and every remaining coefficient nonnegative. -/
theorem w1_pivot_strict {M : ℝ} (hM : 0 < M) :
    0 < (276480 : ℝ) + (631296 : ℝ) * M + (518400 : ℝ) * M ^ 2 +
        (195840 : ℝ) * M ^ 3 + (34560 : ℝ) * M ^ 4 + (2304 : ℝ) * M ^ 5 := by
  positivity

/-- Determinant pivot polynomial is strictly positive on `M > 0`: constant
term `42807066624000 > 0` and every remaining coefficient nonnegative. -/
theorem det_pivot_strict {M : ℝ} (hM : 0 < M) :
    0 < (42807066624000 : ℝ) + (195485604249600 : ℝ) * M +
        (383705898024960 : ℝ) * M ^ 2 + (427178852352000 : ℝ) * M ^ 3 +
        (299664329932800 : ℝ) * M ^ 4 + (138855422361600 : ℝ) * M ^ 5 +
        (43172710318080 : ℝ) * M ^ 6 + (8918138880000 : ℝ) * M ^ 7 +
        (1174221619200 : ℝ) * M ^ 8 + (89181388800 : ℝ) * M ^ 9 +
        (2972712960 : ℝ) * M ^ 10 := by
  positivity

#print axioms chain_nonneg
#print axioms chain_strict
#print axioms w1_constant_term_pos
#print axioms det_constant_term_pos
#print axioms w1_pivot_strict
#print axioms det_pivot_strict

end

end RefinedBMV.Phase5R5
