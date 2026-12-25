module

public import FormalChemResearch.LJ8GlobalMin.Lift

/-!
# Rational scalar certificates on a squared-distance interval

A scalar certificate represents a rational function of the form

    s.val q = c + x q + y q² + u · ljPair q + v · tau q

with integer coefficients.  On an interval `[a, b]` in units of `10⁸`, the
predicate `Scalar.good a b` checks that all nine Bernstein coefficients of the
homogenised degree-eight polynomial are nonnegative.  `Scalar.sound` proves that
`good` implies `0 ≤ s.val q`.  A list of cut points splits a large box interval
into certified pieces (`passes`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open FormalChemResearch.Common

namespace FormalChemResearch.LJ8GlobalMin

/-- Fixed-point scaling of the squared-distance intervals: `10⁸`. -/
def scaleD : ℤ := 100000000

theorem scaleD_pos : (0 : ℝ) < (scaleD : ℝ) := by norm_num [scaleD]

/-- Twice the stationary virial summand used in the archived scalar certificates. -/
def tau (q : ℝ) : ℝ := 2 * (q⁻¹ ^ 6 - q⁻¹ ^ 3)

/-- Integer scalar certificate. -/
structure Scalar where
  c : ℤ
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ

/-- Evaluation of a scalar certificate at a squared distance `q`. -/
def Scalar.val (s : Scalar) (q : ℝ) : ℝ :=
  s.c + s.x * q + s.y * q ^ 2 + s.u * ljPair q + s.v * tau q

/-- Coefficient of `x^(8-k) y^k` after homogenising at `q = (a x + b y)/(d (x + y))`. -/
def Scalar.b0 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u + 2 * s.v) * d ^ 8 * (1 * a ^ 0 * b ^ 0) + (-2 * (s.u + s.v)) * d ^ 5 * (1 * a ^ 3 * b ^ 0) +
    s.c * d ^ 2 * (1 * a ^ 6 * b ^ 0) + s.x * d ^ 1 * (1 * a ^ 7 * b ^ 0) +
    s.y * d ^ 0 * (1 * a ^ 8 * b ^ 0) * 1 + 0

def Scalar.b1 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u + 2 * s.v) * d ^ 8 * (8 * a ^ 0 * b ^ 0) +
    (-2 * (s.u + s.v)) * d ^ 5 * (5 * a ^ 3 * b ^ 0 + 3 * a ^ 2 * b ^ 1) +
    s.c * d ^ 2 * (2 * a ^ 6 * b ^ 0 + 6 * a ^ 5 * b ^ 1) +
    s.x * d ^ 1 * (1 * a ^ 7 * b ^ 0 + 7 * a ^ 6 * b ^ 1) +
    s.y * d ^ 0 * (8 * a ^ 7 * b ^ 1)

def Scalar.b2 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u + 2 * s.v) * d ^ 8 * (28 * a ^ 0 * b ^ 0) +
    (-2 * (s.u + s.v)) * d ^ 5 * (10 * a ^ 3 * b ^ 0 + 15 * a ^ 2 * b ^ 1 + 3 * a ^ 1 * b ^ 2) +
    s.c * d ^ 2 * (1 * a ^ 6 * b ^ 0 + 12 * a ^ 5 * b ^ 1 + 15 * a ^ 4 * b ^ 2) +
    s.x * d ^ 1 * (7 * a ^ 6 * b ^ 1 + 21 * a ^ 5 * b ^ 2) +
    s.y * d ^ 0 * (28 * a ^ 6 * b ^ 2)

def Scalar.b3 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u + 2 * s.v) * d ^ 8 * (56 * a ^ 0 * b ^ 0) +
    (-2 * (s.u + s.v)) * d ^ 5 *
      (10 * a ^ 3 * b ^ 0 + 30 * a ^ 2 * b ^ 1 + 15 * a ^ 1 * b ^ 2 + 1 * a ^ 0 * b ^ 3) +
    s.c * d ^ 2 * (6 * a ^ 5 * b ^ 1 + 30 * a ^ 4 * b ^ 2 + 20 * a ^ 3 * b ^ 3) +
    s.x * d ^ 1 * (21 * a ^ 5 * b ^ 2 + 35 * a ^ 4 * b ^ 3) +
    s.y * d ^ 0 * (56 * a ^ 5 * b ^ 3)

def Scalar.b4 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u + 2 * s.v) * d ^ 8 * (70 * a ^ 0 * b ^ 0) +
    (-2 * (s.u + s.v)) * d ^ 5 *
      (5 * a ^ 3 * b ^ 0 + 30 * a ^ 2 * b ^ 1 + 30 * a ^ 1 * b ^ 2 + 5 * a ^ 0 * b ^ 3) +
    s.c * d ^ 2 * (15 * a ^ 4 * b ^ 2 + 40 * a ^ 3 * b ^ 3 + 15 * a ^ 2 * b ^ 4) +
    s.x * d ^ 1 * (35 * a ^ 4 * b ^ 3 + 35 * a ^ 3 * b ^ 4) +
    s.y * d ^ 0 * (70 * a ^ 4 * b ^ 4)

def Scalar.b5 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u + 2 * s.v) * d ^ 8 * (56 * a ^ 0 * b ^ 0) +
    (-2 * (s.u + s.v)) * d ^ 5 *
      (1 * a ^ 3 * b ^ 0 + 15 * a ^ 2 * b ^ 1 + 30 * a ^ 1 * b ^ 2 + 10 * a ^ 0 * b ^ 3) +
    s.c * d ^ 2 * (20 * a ^ 3 * b ^ 3 + 30 * a ^ 2 * b ^ 4 + 6 * a ^ 1 * b ^ 5) +
    s.x * d ^ 1 * (35 * a ^ 3 * b ^ 4 + 21 * a ^ 2 * b ^ 5) +
    s.y * d ^ 0 * (56 * a ^ 3 * b ^ 5)

def Scalar.b6 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u + 2 * s.v) * d ^ 8 * (28 * a ^ 0 * b ^ 0) +
    (-2 * (s.u + s.v)) * d ^ 5 * (3 * a ^ 2 * b ^ 1 + 15 * a ^ 1 * b ^ 2 + 10 * a ^ 0 * b ^ 3) +
    s.c * d ^ 2 * (15 * a ^ 2 * b ^ 4 + 12 * a ^ 1 * b ^ 5 + 1 * a ^ 0 * b ^ 6) +
    s.x * d ^ 1 * (21 * a ^ 2 * b ^ 5 + 7 * a ^ 1 * b ^ 6) +
    s.y * d ^ 0 * (28 * a ^ 2 * b ^ 6)

def Scalar.b7 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u + 2 * s.v) * d ^ 8 * (8 * a ^ 0 * b ^ 0) +
    (-2 * (s.u + s.v)) * d ^ 5 * (3 * a ^ 1 * b ^ 2 + 5 * a ^ 0 * b ^ 3) +
    s.c * d ^ 2 * (6 * a ^ 1 * b ^ 5 + 2 * a ^ 0 * b ^ 6) +
    s.x * d ^ 1 * (7 * a ^ 1 * b ^ 6 + 1 * a ^ 0 * b ^ 7) +
    s.y * d ^ 0 * (8 * a ^ 1 * b ^ 7)

def Scalar.b8 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u + 2 * s.v) * d ^ 8 * (1 * a ^ 0 * b ^ 0) +
    (-2 * (s.u + s.v)) * d ^ 5 * (1 * a ^ 0 * b ^ 3) +
    s.c * d ^ 2 * (1 * a ^ 0 * b ^ 6) + s.x * d ^ 1 * (1 * a ^ 0 * b ^ 7) +
    s.y * d ^ 0 * (1 * a ^ 0 * b ^ 8)

/-- Interval membership in `10⁸`-scaled units. -/
def Inside (a b : ℤ) (q : ℝ) : Prop :=
  (a : ℝ) ≤ (scaleD : ℝ) * q ∧ (scaleD : ℝ) * q ≤ (b : ℝ)

/-- The Bernstein positivity test on `[a, b]`. -/
def Scalar.good (s : Scalar) (a b : ℤ) : Prop :=
  a < b ∧ 0 ≤ s.b0 scaleD a b ∧ 0 ≤ s.b1 scaleD a b ∧ 0 ≤ s.b2 scaleD a b ∧
    0 ≤ s.b3 scaleD a b ∧ 0 ≤ s.b4 scaleD a b ∧ 0 ≤ s.b5 scaleD a b ∧
    0 ≤ s.b6 scaleD a b ∧ 0 ≤ s.b7 scaleD a b ∧ 0 ≤ s.b8 scaleD a b

instance (s : Scalar) (a b : ℤ) : Decidable (s.good a b) := by
  unfold Scalar.good
  infer_instance

private theorem bernstein_expansion (s : Scalar) (d a b : ℤ) (x y : ℝ) :
    (s.b0 d a b : ℝ) * x ^ 8 * y ^ 0 +
    (s.b1 d a b : ℝ) * x ^ 7 * y ^ 1 +
    (s.b2 d a b : ℝ) * x ^ 6 * y ^ 2 +
    (s.b3 d a b : ℝ) * x ^ 5 * y ^ 3 +
    (s.b4 d a b : ℝ) * x ^ 4 * y ^ 4 +
    (s.b5 d a b : ℝ) * x ^ 3 * y ^ 5 +
    (s.b6 d a b : ℝ) * x ^ 2 * y ^ 6 +
    (s.b7 d a b : ℝ) * x ^ 1 * y ^ 7 +
    (s.b8 d a b : ℝ) * x ^ 0 * y ^ 8 =
    let r := (a : ℝ) * x + (b : ℝ) * y
    let t := (d : ℝ) * (x + y)
    ((s.u : ℝ) + 2 * (s.v : ℝ)) * t ^ 8 - 2 * ((s.u : ℝ) + (s.v : ℝ)) * r ^ 3 * t ^ 5 +
      (s.c : ℝ) * r ^ 6 * t ^ 2 + (s.x : ℝ) * r ^ 7 * t + (s.y : ℝ) * r ^ 8 := by
  simp only [Scalar.b0, Scalar.b1, Scalar.b2, Scalar.b3, Scalar.b4, Scalar.b5,
    Scalar.b6, Scalar.b7, Scalar.b8]
  push_cast
  ring

/-- Soundness of the Bernstein test: `good a b` implies nonnegativity on `[a, b]`. -/
theorem Scalar.sound {s : Scalar} {a b : ℤ} {q : ℝ} (h : s.good a b)
    (hq : 0 < q) (hi : Inside a b q) : 0 ≤ s.val q := by
  rcases h with ⟨hab, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  let x : ℝ := (b : ℝ) - (scaleD : ℝ) * q
  let y : ℝ := (scaleD : ℝ) * q - (a : ℝ)
  have hx : 0 ≤ x := sub_nonneg.mpr hi.2
  have hy : 0 ≤ y := sub_nonneg.mpr hi.1
  have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have ht : 0 < (scaleD : ℝ) * (x + y) := by
    apply mul_pos scaleD_pos
    dsimp only [x, y]
    linarith only [hlt]
  have hr : (a : ℝ) * x + (b : ℝ) * y = q * ((scaleD : ℝ) * (x + y)) := by
    dsimp only [x, y]
    ring
  have hh := bernstein_expansion s scaleD a b x y
  dsimp only at hh
  have hn : 0 ≤
      (s.b0 scaleD a b : ℝ) * x ^ 8 * y ^ 0 +
      (s.b1 scaleD a b : ℝ) * x ^ 7 * y ^ 1 +
      (s.b2 scaleD a b : ℝ) * x ^ 6 * y ^ 2 +
      (s.b3 scaleD a b : ℝ) * x ^ 5 * y ^ 3 +
      (s.b4 scaleD a b : ℝ) * x ^ 4 * y ^ 4 +
      (s.b5 scaleD a b : ℝ) * x ^ 3 * y ^ 5 +
      (s.b6 scaleD a b : ℝ) * x ^ 2 * y ^ 6 +
      (s.b7 scaleD a b : ℝ) * x ^ 1 * y ^ 7 +
      (s.b8 scaleD a b : ℝ) * x ^ 0 * y ^ 8 := by
    have h0' : (0 : ℝ) ≤ (s.b0 scaleD a b : ℝ) := by exact_mod_cast h0
    have h1' : (0 : ℝ) ≤ (s.b1 scaleD a b : ℝ) := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ (s.b2 scaleD a b : ℝ) := by exact_mod_cast h2
    have h3' : (0 : ℝ) ≤ (s.b3 scaleD a b : ℝ) := by exact_mod_cast h3
    have h4' : (0 : ℝ) ≤ (s.b4 scaleD a b : ℝ) := by exact_mod_cast h4
    have h5' : (0 : ℝ) ≤ (s.b5 scaleD a b : ℝ) := by exact_mod_cast h5
    have h6' : (0 : ℝ) ≤ (s.b6 scaleD a b : ℝ) := by exact_mod_cast h6
    have h7' : (0 : ℝ) ≤ (s.b7 scaleD a b : ℝ) := by exact_mod_cast h7
    have h8' : (0 : ℝ) ≤ (s.b8 scaleD a b : ℝ) := by exact_mod_cast h8
    positivity
  rw [hh, hr] at hn
  apply nonneg_of_mul_nonneg_left _ (show 0 < q ^ 6 * ((scaleD : ℝ) * (x + y)) ^ 8 by positivity)
  unfold Scalar.val tau
  rw [ljPair_eq]
  convert hn using 1
  field_simp
  ring

/-- Check a list of cut points: each subinterval is checked by `Scalar.good`. -/
def passes (s : Scalar) (b : ℤ) : ℤ → List ℤ → Bool
  | a, [] => decide (s.good a b)
  | a, t :: ts => decide (s.good a t) && passes s b t ts

/-- Soundness of the cut-point check. -/
theorem passes_sound {s : Scalar} {a b : ℤ} {q : ℝ} (ts : List ℤ) (hq : 0 < q)
    (h : Inside a b q) (ok : passes s b a ts = true) : 0 ≤ s.val q := by
  induction ts generalizing a with
  | nil =>
    simp only [passes, decide_eq_true_eq] at ok
    exact s.sound ok hq h
  | cons t ts ih =>
    simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases le_total ((scaleD : ℝ) * q) (t : ℝ) with hlt | hge
    · exact s.sound ok.1 hq ⟨h.1, hlt⟩
    · exact ih (a := t) ⟨hge, h.2⟩ ok.2

end FormalChemResearch.LJ8GlobalMin
