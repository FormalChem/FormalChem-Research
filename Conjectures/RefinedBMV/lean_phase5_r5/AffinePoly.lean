import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Affine multiplication

Coefficient lists are in increasing degree. Advancing a cell by slope
difference `s` and offset difference `o` multiplies its polynomial by
`s*X + (s+o)`. The evaluation identity holds without any sign condition
on these differences. -/

namespace RefinedBMV.Phase5R5

/-! ## Polynomial evaluation and the advance -/

/-- Evaluate a coefficient list as a polynomial in `X` (least significant
first): `polyVal X [c0, c1, …] = c0 + c1·X + c2·X² + …`. -/
def polyVal (X : ℝ) (c : List ℤ) : ℝ :=
  c.foldr (fun a acc => (a : ℝ) + X * acc) (0 : ℝ)

/-- One affine Newton advance with rate differences `s` (log-gap slope) and
`o` (intercept offset), carrying `prev` as the preceding coefficient. -/
def adv (s o : ℤ) : List ℤ → ℤ → List ℤ
  | [], prev => [s * prev]
  | c :: cs, prev => ((o + s) * c + s * prev) :: adv s o cs c

/-- Generalised advance identity: carrying `prev` adds the boundary term
`s·prev`. -/
theorem polyVal_adv_aux (X : ℝ) (s o : ℤ) :
    ∀ (c : List ℤ) (prev : ℤ),
      polyVal X (adv s o c prev) =
        ((s : ℝ) * X + ((s : ℝ) + (o : ℝ))) * polyVal X c + (s : ℝ) * (prev : ℝ) := by
  intro c
  induction c with
  | nil =>
      intro prev
      simp [adv, polyVal]
  | cons a as ih =>
      intro prev
      have h := ih a
      show ((((o + s) * a + s * prev : ℤ)) : ℝ) + X * polyVal X (adv s o as a) =
        ((s : ℝ) * X + ((s : ℝ) + (o : ℝ))) * ((a : ℝ) + X * polyVal X as) +
          (s : ℝ) * (prev : ℝ)
      rw [h]
      push_cast
      ring

/-- `adv s o c 0` multiplies the polynomial with coefficients `c` by the affine
factor `s·X + (s + o)`: the R5 polynomial-re-encoding invariance obligation,
proved in the kernel for arbitrary integer coefficient lists. -/
theorem polyVal_adv (X : ℝ) (s o : ℤ) (c : List ℤ) :
    polyVal X (adv s o c 0) = ((s : ℝ) * X + ((s : ℝ) + (o : ℝ))) * polyVal X c := by
  have h := polyVal_adv_aux X s o c 0
  simpa using h

/-- The affine factor is nonnegative on the ray when the slope is
nonnegative and the offset does not cross: `s ≥ 0` holds because the replay
list is sorted by log-gap slope, `o + s ≥ 0` is the rate-pair non-crossing
condition. -/
theorem factor_nonneg {X : ℝ} {s o : ℤ} (hX : 0 ≤ X) (hs : 0 ≤ s) (hos : 0 ≤ o + s) :
    0 ≤ (s : ℝ) * X + ((s : ℝ) + (o : ℝ)) := by
  have hs' : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hos' : (0 : ℝ) ≤ (o : ℝ) + (s : ℝ) := by
    have hcast : (((o + s : ℤ)) : ℝ) = (o : ℝ) + (s : ℝ) := by push_cast; ring
    calc (0 : ℝ) ≤ (((o + s : ℤ)) : ℝ) := by exact_mod_cast hos
      _ = (o : ℝ) + (s : ℝ) := hcast
  nlinarith [mul_nonneg hs' hX]

/-! ## Nonnegative coefficient vectors -/

/-- A coefficient list with every entry nonnegative evaluates nonnegatively on
the ray `X ≥ 0`.  This is the only analytic input the continuum side needs
from the integer replay. -/
theorem polyVal_nonneg {X : ℝ} {c : List ℤ} (hX : 0 ≤ X) (h : ∀ v ∈ c, (0 : ℤ) ≤ v) :
    0 ≤ polyVal X c := by
  induction c with
  | nil => simp [polyVal]
  | cons a as ih =>
      have ha : (0 : ℤ) ≤ a := h a (by simp)
      have has : ∀ v ∈ as, (0 : ℤ) ≤ v := fun v hv => h v (by simp [hv])
      have hhead : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have htail : 0 ≤ X * polyVal X as := mul_nonneg hX (ih has)
      simp only [polyVal]
      exact add_nonneg hhead htail

/-- A nonnegative coefficient list survives an advance whose rate differences
satisfy `s ≥ 0` and `o + s ≥ 0`.  This is the step that lets the replay check
one achieved pivot per annihilation instead of bounding every intermediate
term. -/
theorem adv_nonneg {s o : ℤ} (hs : 0 ≤ s) (hos : 0 ≤ o + s) :
    ∀ (c : List ℤ) (prev : ℤ), (0 : ℤ) ≤ prev → (∀ v ∈ c, (0 : ℤ) ≤ v) →
      ∀ v ∈ adv s o c prev, (0 : ℤ) ≤ v := by
  intro c
  induction c with
  | nil =>
      intro prev hprev _
      have hmul : (0 : ℤ) ≤ s * prev := mul_nonneg hs hprev
      simpa [adv] using hmul
  | cons a as ih =>
      intro prev hprev h
      have ha : (0 : ℤ) ≤ a := h a (by simp)
      have has : ∀ v ∈ as, (0 : ℤ) ≤ v := fun v hv => h v (by simp [hv])
      have h1 : (0 : ℤ) ≤ (o + s) * a := mul_nonneg hos ha
      have h2 : (0 : ℤ) ≤ s * prev := mul_nonneg hs hprev
      have hhead : (0 : ℤ) ≤ (o + s) * a + s * prev := by linarith
      have htail := ih a ha has
      intro v hv
      simp only [adv] at hv
      rcases List.mem_cons.mp hv with rfl | hmem
      · exact hhead
      · exact htail v hmem

#print axioms polyVal_adv_aux
#print axioms polyVal_adv
#print axioms factor_nonneg
#print axioms polyVal_nonneg
#print axioms adv_nonneg

end RefinedBMV.Phase5R5
