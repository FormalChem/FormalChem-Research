import Conjectures.RefinedBMV.Phase6QmALT.Spectral
import Mathlib.Analysis.Complex.Hadamard

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase6QmALT
open Complex.HadamardThreeLines
open scoped Matrix
open Matrix
noncomputable section

variable {m d : ℕ}

structure StripFunction (m : ℕ) (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  bound : ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) m → ‖f z‖ ≤ C

namespace StripFunction

lemma const (c : ℂ) : StripFunction m (fun _ => c) :=
  ⟨differentiable_const _, ‖c‖, fun _ _ => le_rfl⟩

lemma mul {f g : ℂ → ℂ} (hf : StripFunction m f) (hg : StripFunction m g) :
    StripFunction m (fun z => f z * g z) := by
  obtain ⟨a, ha⟩ := hf.bound
  obtain ⟨b, hb⟩ := hg.bound
  refine ⟨hf.diff.mul hg.diff, a * b, fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (ha z hz) (hb z hz) (norm_nonneg _) ((norm_nonneg _).trans (ha z hz))

lemma sum {ι : Type} [Fintype ι] {f : ι → ℂ → ℂ} (hf : ∀ i, StripFunction m (f i)) :
    StripFunction m (fun z => ∑ i, f i z) := by
  choose C hC using fun i => (hf i).bound
  refine ⟨Differentiable.fun_sum fun i _ => (hf i).diff, ∑ i, C i, fun z hz => ?_⟩
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i z hz)

lemma reflect {f : ℂ → ℂ} (hf : StripFunction m f) :
    StripFunction m (fun z => f (m - z)) := by
  obtain ⟨a, ha⟩ := hf.bound
  refine ⟨hf.diff.comp (differentiable_const _ |>.sub differentiable_id), a, fun z hz => ha _ ?_⟩
  simp only [Complex.sub_re, Complex.natCast_re, Set.mem_Icc]
  exact ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩

lemma interpolate {f : ℂ → ℂ} (hf : StripFunction m f) (hm : 1 ≤ m)
    {L R : ℝ} (hR : 0 ≤ R) (hval : ‖f 1‖ = L)
    (hl : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ L)
    (hr : ∀ z : ℂ, z.re = m → ‖f z‖ ≤ R) : L ≤ R := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := by linarith
  obtain ⟨C, hC⟩ := hf.bound
  have hB : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 m) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hC z hz
  have hz : (1 : ℂ) ∈ verticalClosedStrip 0 m := ⟨zero_le_one, hm'⟩
  have h := norm_le_interp_of_mem_verticalClosedStrip' hp hz hf.diff.diffContOnCl hB hl hr
  rw [hval, Complex.one_re, sub_zero, sub_zero] at h
  by_contra! hlt
  have hL := hR.trans_lt hlt
  have ht : 0 < 1 / (m : ℝ) := by positivity
  have hlt' := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hR hlt ht)
    (Real.rpow_pos_of_pos hL (1 - 1 / (m : ℝ)))
  rw [← Real.rpow_add hL, sub_add_cancel, Real.rpow_one] at hlt'
  exact (lt_irrefl L) (h.trans_lt hlt')

end StripFunction

def magnitude (x : ℝ) (z : ℂ) : ℂ :=
  if x = 0 then 0 else Complex.exp (z * (Real.log |x| : ℂ))

def signedPower (x : ℝ) (z : ℂ) : ℂ :=
  if x < 0 then -magnitude x z else magnitude x z

lemma magnitude_strip (x : ℝ) : StripFunction m (magnitude x) := by
  unfold magnitude
  by_cases hx : x = 0
  · simpa [hx] using (StripFunction.const (m := m) 0)
  simp only [ite_eq_right hx]
  refine ⟨by fun_prop, Real.exp (m * abs (Real.log |x|)), fun z hz => ?_⟩
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) hz.1 |>.trans
    (mul_le_mul_of_nonneg_right hz.2 (abs_nonneg _)))

lemma signed_strip (x : ℝ) : StripFunction m (signedPower x) := by
  unfold signedPower
  by_cases hx : x < 0
  · simpa [hx] using (StripFunction.const (m := m) (-1)).mul (magnitude_strip x)
  simpa [hx] using (magnitude_strip (m := m) x)

lemma norm_magnitude_zero (x : ℝ) {z : ℂ} (hz : z.re = 0) : ‖magnitude x z‖ ≤ 1 := by
  by_cases hx : x = 0 <;> simp [magnitude, hx, Complex.norm_exp, Complex.mul_re, hz]

lemma norm_magnitude_nat (x : ℝ) {z : ℂ} (hz : z.re = m) (hm : 1 ≤ m) :
    ‖magnitude x z‖ = |x| ^ m := by
  by_cases hx : x = 0
  · simp [hx, magnitude, zero_pow (show m ≠ 0 by omega)]
  simp [magnitude, hx, -Real.log_abs, Complex.norm_exp, Complex.mul_re, hz, Real.exp_nat_mul,
    Real.exp_log (abs_pos.mpr hx)]

lemma norm_signed (x : ℝ) (z : ℂ) : ‖signedPower x z‖ = ‖magnitude x z‖ := by
  unfold signedPower
  split <;> simp

lemma magnitude_one (x : ℝ) : magnitude x 1 = (|x| : ℝ) := by
  by_cases hx : x = 0
  · simp [hx, magnitude]
  simp [magnitude, hx, -Real.log_abs, ← Complex.ofReal_exp, Real.exp_log (abs_pos.mpr hx)]

lemma signed_one (x : ℝ) : signedPower x 1 = x := by
  rw [signedPower, magnitude_one]
  split
  · rename_i hx
    simp [abs_of_neg hx]
  · rename_i hx
    simp [abs_of_nonneg (le_of_not_gt hx)]

lemma signed_weight (x : ℝ) (hm : 1 ≤ m) :
    signedPower x (m - 1) * (x : ℂ) = ((|x| ^ m : ℝ) : ℂ) := by
  by_cases hx : x = 0
  · simp [hx, zero_pow (show m ≠ 0 by omega)]
  have hw : magnitude x (m - 1) * magnitude x 1 = ((|x| ^ m : ℝ) : ℂ) := by
    simp only [magnitude, ite_eq_right hx, ← Complex.exp_add, ← add_mul, sub_add_cancel,
      Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log (abs_pos.mpr hx), Complex.ofReal_pow]
  rw [← hw, magnitude_one, signedPower]
  split
  · rename_i hn
    simp [abs_of_neg hn]
  · rename_i hn
    simp [abs_of_nonneg (le_of_not_gt hn)]

end
end RefinedBMV.Phase6QmALT
