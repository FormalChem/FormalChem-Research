module

public import FormalChemResearch.Morse8GlobalMin.Band

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common
open Matrix

/-! ### The four-parameter `D_{2d}` orbit model -/

abbrev Params := Fin 4 → ℝ
abbrev Window := Fin 4 → Band
abbrev Orbit := Fin 7

def model (x : Params) : ConfigN 8 :=
  ![![-x 0, 0, -x 2], ![x 0, 0, -x 2], ![0, x 0, x 2], ![0, -x 0, x 2],
    ![0, x 1, -x 3], ![x 1, 0, x 3], ![-x 1, 0, x 3], ![0, -x 1, -x 3]]

def form : Orbit → Fin 4 → Fin 4 → ℚ :=
  ![![![2, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![2, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 4, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 4]],
    ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, -2], ![0, 0, -2, 2]],
    ![![1, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 1]],
    ![![1, -1, 0, 0], ![-1, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 1]]]

def factor : Orbit → ℚ := ![2, 2, 1, 1, 1 / 2, 1, 1]

def orbitOf : Fin 8 → Fin 8 → Orbit :=
  ![![0, 0, 2, 2, 4, 5, 6, 4], ![0, 0, 2, 2, 4, 6, 5, 4],
    ![2, 2, 0, 0, 6, 4, 4, 5], ![2, 2, 0, 0, 5, 4, 4, 6],
    ![4, 4, 6, 5, 0, 3, 3, 1], ![5, 6, 4, 4, 3, 0, 1, 3],
    ![6, 5, 4, 4, 3, 1, 0, 3], ![4, 4, 5, 6, 1, 3, 3, 0]]

noncomputable def axis (x : Params) (k : Orbit) (i : Fin 4) : ℝ :=
  ∑ j, (form k i j : ℝ) * x j

noncomputable def orbitQ (x : Params) (k : Orbit) : ℝ :=
  (factor k : ℝ) * ∑ i, axis x k i * x i

noncomputable def forceSum (x : Params) (g : Orbit → ℝ) (i : Fin 4) : ℝ :=
  ∑ k, g k * axis x k i

noncomputable def orbitForce (x : Params) : Params :=
  forceSum x (fun k => morseGamma (Real.sqrt (orbitQ x k)))

def axisBox (b : Window) (k : Orbit) (i : Fin 4) : Band :=
  bandSum fun j => exactBand (form k i j) * b j

def orbitBox (b : Window) (k : Orbit) : Band :=
  exactBand (factor k) * bandSum fun i => axisBox b k i * b i

def InWindow (b : Window) (x : Params) : Prop := ∀ i, (b i).holds (x i)

theorem axis_bound {b : Window} {x : Params} (h : InWindow b x) (k : Orbit) (i : Fin 4) :
    (axisBox b k i).holds (axis x k i) :=
  sum_holds fun j => (exact_holds _).mul (h j)

theorem orbit_bound {b : Window} {x : Params} (h : InWindow b x) (k : Orbit) :
    (orbitBox b k).holds (orbitQ x k) :=
  (exact_holds _).mul (sum_holds fun i => (axis_bound h k i).mul (h i))

theorem model_centered (x : Params) : centered (model x) := by
  intro i
  fin_cases i <;> simp [model, Fin.sum_univ_succ]

set_option maxHeartbeats 8000000 in
theorem model_distance (x : Params) (i j : Fin 8) (hne : i ≠ j) :
    sqDist (model x) i j = orbitQ x (orbitOf i j) := by
  fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
  all_goals
    norm_num [model, sqDist, dotProduct, orbitQ, axis, form, factor, orbitOf,
      Fin.sum_univ_succ]
    ring

abbrev modelMat (x : Params) : Matrix (Fin 8) (Fin 3) ℝ := Matrix.of (model x)

theorem model_gram (x : Params) (lam : ℝ)
    (ha : lam ≤ 2 * (x 0) ^ 2 + 2 * (x 1) ^ 2)
    (hb : lam ≤ 4 * (x 2) ^ 2 + 4 * (x 3) ^ 2) :
    gramLower lam ((modelMat x)ᵀ * modelMat x) := by
  intro v
  rw [quadratic, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [Matrix.mulVec, dotProduct, modelMat, Matrix.of_apply, model, Fin.sum_univ_succ]
  simp
  linarith only [mul_le_mul_of_nonneg_right ha (add_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1))),
    mul_le_mul_of_nonneg_right hb (sq_nonneg (v 2))]

abbrev Centre := Fin 8 → Fin 3 → ℚ

def reference (c : Centre) : ConfigN 8 := fun i a => (c i a : ℝ)

def orbitError (b : Window) (c : Centre) : ℚ :=
  ∑ p ∈ unorderedPairs 8, ((exactBand (∑ a, (c p.1 a - c p.2 a) ^ 2)
    - orbitBox b (orbitOf p.1 p.2)).mag) ^ 2

theorem orbit_error {b : Window} {x : Params} (h : InWindow b x) (c : Centre) :
    distanceError (reference c) (model x) ≤ (orbitError b c : ℝ) := by
  unfold distanceError orbitError
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro p hp
  rw [model_distance x _ _ (ne_of_lt (Finset.mem_filter.mp hp).2), Rat.cast_pow]
  have he := ((exact_holds (∑ a, (c p.1 a - c p.2 a) ^ 2)).sub
    (orbit_bound h (orbitOf p.1 p.2))).bound
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hh
  simp only [Rat.cast_sum, Rat.cast_pow, Rat.cast_sub] at hh
  rw [sqDist_eq_sum]
  simp only [reference]
  exact hh

end FormalChemResearch.Morse8GlobalMin
