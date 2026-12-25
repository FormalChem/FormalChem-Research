module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ShellDistance
public import FormalChemResearch.UniversalIonization.HeliumSharp.He2CoreData

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

open HeShell AtomicIonization.HeliumSharp

namespace HeShell

private theorem re_mul_real (z : ℂ) (x : ℝ) : ((x:ℂ) * z).re = x*z.re := by
  simp [Complex.mul_re]

/-- Subtract a fixed multiple of the input before estimating the off-diagonal entry. -/
theorem cross_schur {u v : PairL} (hu : dw u) (ho : ⟪u,v⟫_ℂ = 0) (a b : ℝ) :
    0 ≤ distMom 2 u - 2*a*distMom 1 u + a^2*‖u‖^2 -
      2*b*(⟪timesD u,v⟫_ℂ).re + b^2*‖v‖^2 := by
  have h := sq_nonneg ‖(timesD u - (a:ℂ) • u) - (b:ℂ) • v‖
  rw [norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),timesD_sq hu,
    inner_smul_right,timesD_self hu,inner_smul_right,inner_sub_left,
    inner_smul_left,ho,mul_zero,sub_zero] at h
  simp only [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    RCLike.re_to_complex,re_mul_real,Complex.ofReal_re] at h
  linarith only [h]

theorem three_distance {v : PairL} (hv : shell 3 v) : distMom 1 v ≤ 29/4 * ‖v‖^2 := by
  apply dist_cs (shell_dw (by decide) hv) (by norm_num)
  have h := pair_distance_squared 3 (by decide) (by decide) v hv
  norm_num at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end HeShell

theorem shell_schur (u v : PairL) (hu : shell 2 u) (hv : shell 3 v) :
    distMom 1 (u+v) ≤ 16/5 * ‖u‖^2 + 144/5 * ‖v‖^2 := by
  have hw := shell_dw (by decide) hu
  have hz := shell_dw (by decide) hv
  have h := cross_schur hw (pair_orth (by decide) (by decide) hu hv) (47/15) (144/5-29/4)
  have h2 := pair_distance_squared 2 (by decide) (by decide) u hu
  rw [ite_eq_left rfl] at h2
  have hs := mul_nonneg (show 0 ≤ schurSlack (47/15) by rw [block_schur_slack]; norm_num)
    (sq_nonneg ‖u‖)
  unfold schurSlack at hs
  rw [dist_add hw hz]
  linarith only [h,h2,shell_distance u hu,three_distance hv,hs]

end
end AtomicIonization.Unconditional
