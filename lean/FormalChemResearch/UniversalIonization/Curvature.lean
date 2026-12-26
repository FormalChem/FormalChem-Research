module

public import FormalChemResearch.UniversalIonization.Enclosure
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization.Certificate
open Real

def first (u : ℝ) : Modes → ℝ
  | [] => 0
  | (c,w)::xs => c * (-sin (w*u) * w) + first u xs

def second (u : ℝ) : Modes → ℝ
  | [] => 0
  | (c,w)::xs => -c * w^2 * cos (w*u) + second u xs

theorem derivatives (u : ℝ) (xs : Modes) :
    HasDerivAt (fun y => harmonic y xs) (first u xs) u ∧
    HasDerivAt (fun y => first y xs) (second u xs) u := by
  induction xs with
  | nil => simp [harmonic, first, second, hasDerivAt_const]
  | cons p xs ih =>
    obtain ⟨c,w⟩ := p
    have h : HasDerivAt (fun y : ℝ => w*y) (w : ℝ) u := by
      simpa using (hasDerivAt_id' u).const_mul (w : ℝ)
    refine ⟨(h.cos.const_mul (c : ℝ)).add ih.1, ?_⟩
    convert ((h.sin.neg.mul_const (w : ℝ)).const_mul (c : ℝ)).add ih.2 using 1
    · rfl
    simp only [second]
    ring

def slope (d : Data) (u : ℝ) :=
  (1-(d.κ : ℝ))/2 * exp u + d.κ/2 * exp (-u) -
    d.b/2 * exp (-d.b*u) - first u d.modes

def bend (d : Data) (u : ℝ) :=
  (1-(d.κ : ℝ))/2 * exp u - d.κ/2 * exp (-u) +
    (d.b : ℝ)^2/2 * exp (-d.b*u) - second u d.modes

theorem witness_derivatives (d : Data) (u : ℝ) :
    HasDerivAt (witness d) (slope d u) u ∧ HasDerivAt (slope d) (bend d u) u := by
  have e := (Real.hasDerivAt_exp u).const_mul ((1-(d.κ : ℝ))/2)
  have f := ((hasDerivAt_id' u).neg.exp).const_mul ((d.κ : ℝ)/2)
  have g := ((hasDerivAt_id' u).const_mul (-(d.b : ℝ))).exp
  obtain ⟨h,k⟩ := derivatives u d.modes
  constructor
  · convert (((e.sub f).add (g.const_mul (1/2 : ℝ))).sub h) using 1
    · rfl
    unfold slope
    simp only [Pi.neg_apply]
    ring
  · convert (((e.add f).sub (g.const_mul ((d.b : ℝ)/2))).sub k) using 1
    · rfl
    unfold bend
    simp only [Pi.neg_apply]
    ring

theorem exp_three : 20 ≤ exp 3 ∧ exp 3 ≤ 21 := by
  rw [show (3 : ℝ) = (3 : ℕ)*1 by norm_num, Real.exp_nat_mul]
  constructor
  · exact le_trans (by norm_num : (20:ℝ) ≤ 2.7182818283^3)
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3)
  · exact le_trans (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 3) (by norm_num)

def moment : Modes → ℝ
  | [] => 0
  | (c,w)::xs => |(c : ℝ)| * (w : ℝ)^2 + moment xs

def amplitude : Modes → ℝ
  | [] => 0
  | (c,_)::xs => |(c : ℝ)| + amplitude xs

theorem wave_bounds (u : ℝ) (xs : Modes) :
    harmonic u xs ≤ amplitude xs ∧ -second u xs ≤ moment xs := by
  induction xs with
  | nil => simp [harmonic, second, moment, amplitude]
  | cons p xs ih =>
    obtain ⟨c,w⟩ := p
    have hc : c * cos (w*u) ≤ |(c : ℝ)| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    simp only [harmonic, amplitude, second, moment]
    refine ⟨add_le_add hc ih.1, ?_⟩
    linarith only [ih.2, mul_le_mul_of_nonneg_right hc (sq_nonneg (w : ℝ))]

structure Valid (d : Data) : Prop where
  k0 : 0 ≤ (d.κ : ℝ)
  k1 : (d.κ : ℝ) ≤ 1
  b0 : 0 ≤ (d.b : ℝ)
  m0 : 0 ≤ (d.curvature : ℝ)
  cap : (1-(d.κ : ℝ))/2 * 21 + (d.b : ℝ)^2/2 + moment d.modes ≤ d.curvature
  tail : amplitude d.modes ≤ (1-(d.κ : ℝ))/2 * 20 - d.κ/40

theorem bend_bound {d : Data} (h : Valid d) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 3) :
    bend d u ≤ d.curvature := by
  have he := (exp_le_exp.mpr hu.2).trans exp_three.2
  have hf := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h.b0 hu.1))
  unfold bend
  rw [neg_mul]
  linarith only [h.cap, (wave_bounds u d.modes).2,
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h.k1),
    mul_le_mul_of_nonneg_left hf (sq_nonneg (d.b : ℝ)),
    mul_nonneg h.k0 (exp_pos (-u)).le]

theorem tail_bound {d : Data} (h : Valid d) {u : ℝ} (hu : 3 ≤ u) :
    0 ≤ witness d u := by
  have he := exp_three.1.trans (exp_le_exp.mpr hu)
  have hf : exp (-u) ≤ 1/20 := by
    rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) he
  unfold witness
  linarith only [h.tail, (wave_bounds u d.modes).1,
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h.k1),
    mul_le_mul_of_nonneg_left hf h.k0, exp_pos (-(d.b : ℝ)*u)]

end UniversalIonization.Certificate
