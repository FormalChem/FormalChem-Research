module

public import FormalChemResearch.PerdewSunFx.AngleTable

public import FormalChemResearch.PerdewSunFx.Contraction

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Axis
open Complex
noncomputable section

@[expose] def asC (p : Pair) : ℂ := p.1 + p.2*I
@[expose] def leftFactor (c : ℝ) : ℂ := 32768 - c*I
@[expose] def rightFactor (c : ℝ) : ℂ := 32768 + c*I

theorem left_lower (c : ℝ) : 32768 ≤ ‖leftFactor c‖ := by
  simpa [leftFactor] using abs_re_le_norm (leftFactor c)

theorem left_upper {c : ℝ} (hc : |c| ≤ 32768) : ‖leftFactor c‖ ≤ 65536 := by
  refine (norm_sub_le (32768:ℂ) (c*I)).trans ?_
  rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  norm_num
  linarith

theorem factor_norm (c : ℝ) : ‖leftFactor c‖ = ‖rightFactor c‖ := by
  rw [show leftFactor c = star (rightFactor c) by simp [leftFactor,rightFactor,sub_eq_add_neg],
    norm_star]

private theorem floor_error (n d : ℤ) (hd : 0 < d) :
    |(n:ℝ) - (d:ℝ) * (↑(n/d):ℝ)| ≤ (d:ℝ) := by
  have he : |n - d * (n/d)| ≤ d := by
    rw [← Int.emod_def,abs_of_nonneg (Int.emod_nonneg _ hd.ne')]
    exact (Int.emod_lt_of_pos _ hd).le
  exact_mod_cast he

theorem rotation_error (e : PanelEdge) (p z : Pair) (hc : |(center e:ℝ)| ≤ 32768) :
    ‖rightFactor (center e) * asC p + radius e * I * asC z -
        leftFactor (center e) * asC (rotate e p z)‖ ≤ 131072 := by
  let c := center e
  let d : ℤ := 32768^2+c^2
  let a : ℤ := 32768*p.1-c*p.2-radius e*z.2
  let b : ℤ := 32768*p.2+c*p.1+radius e*z.1
  let v := rightFactor (center e) * asC p + radius e * I * asC z -
        leftFactor (center e) * asC (rotate e p z)
  have hd : 0 < d := by unfold d; positivity
  have hre : |(rightFactor c * v).re| ≤ (d:ℝ) := by
    have hh := floor_error (32768*a-c*b) d hd
    convert hh using 2
    simp [v,rightFactor,leftFactor,asC,rotate,d,a,b,c]
    ring
  have him : |(rightFactor c * v).im| ≤ (d:ℝ) := by
    have hh := floor_error (32768*b+c*a) d hd
    convert hh using 2
    simp [v,rightFactor,leftFactor,asC,rotate,d,a,b,c]
    ring
  have h := (norm_le_abs_re_add_abs_im (rightFactor c*v)).trans (add_le_add hre him)
  have he : (d:ℝ) = ‖rightFactor c‖^2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply,d,rightFactor]
    ring
  rw [norm_mul,he] at h
  have hl := left_lower c
  have hu := left_upper hc
  rw [factor_norm] at hl hu
  apply le_of_mul_le_mul_left _ (by linarith : 0 < ‖rightFactor c‖)
  exact h.trans (by change ‖rightFactor c‖ ≤ 65536 at hu; nlinarith)

end
end Axis

end FormalChemResearch.PerdewSunFx.D128
