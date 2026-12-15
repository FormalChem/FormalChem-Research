import PerdewSunSchurPSD.TwoCellCompression
import PerdewSunSchurPSD.TwoDropletMoments
import PerdewSunSchurPSD.M2UniformCertified

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

/-!
# Asymmetric two-droplet fixed-`μ = s₊` obstruction (WP-4A-3, Part 1)

Assembling the compression inequality (`TwoCellCompression`) with the exact Newton/Beta
moments (`TwoDropletMoments`) for the two-droplet cloud (core mass `151/150` at radius `1`,
halo mass `149/150` at radius `10000`, centres `10002` apart), under the explicit
hypothesis `AdmissibleTwoCellScreen`, gives the restricted-method obstruction

`C_PS < 1093136/1000000 < Y / I_cloud`.

This is explicitly scoped to the prescribed two-cell fixed-`μ = s₊` screen cost `Y`
(the exact positive-part screen cost of `barrier.py`), **not** an exchange-energy
counterexample: it says the restricted fixed-`μ` cell-partition screening family cannot
certify the Perdew–Sun bound for this cloud.  `C_PS = 1174/1000 · diracConstant`.
-/

namespace PerdewSunSchurPSD

open TwoDroplet

/-- The Perdew–Sun threshold `C_PS = 1174/1000 · (3/4)(6/π)^{1/3}` is strictly below the
rational gauge `1093136/1000000` (via the π-cancelling cube comparison). -/
theorem cPS_lt_gauge : 1174 / 1000 * diracConstant < (1093136 / 1000000 : ℝ) := by
  have hcube : ((6 / Real.pi) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 6 / Real.pi := by
    simpa [one_div] using Real.rpow_inv_natCast_pow (x := 6 / Real.pi)
      (by positivity) (by decide : 3 ≠ 0)
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  have hπpos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hrewrite : (1174 / 1000 * diracConstant) ^ 3
      = (1174 / 1000 : ℝ) ^ 3 * (81 / 32) / Real.pi := by
    unfold diracConstant
    rw [mul_pow, mul_pow, hcube]
    field_simp
    ring
  rw [hrewrite, div_lt_iff₀ hπpos]
  -- goal: (1174/1000)^3 * (81/32) < (1093136/1000000)^3 * π
  have hmargin : (1174/1000:ℝ)^3*(81/32) < (1093136/1000000)^3*(3141592/1000000) := by norm_num
  have hpi : (3141592 / 1000000 : ℝ) ≤ Real.pi := by
    rw [show (3141592 / 1000000 : ℝ) = 3.141592 by norm_num]; exact Real.pi_gt_d6.le
  have hT : (0 : ℝ) ≤ (1093136 / 1000000) ^ 3 := by positivity
  nlinarith [hmargin, mul_le_mul_of_nonneg_left hpi hT]

/-- Cost of the prescribed fixed-price two-cell method on the concrete cloud. -/
theorem two_droplet_cost_gt_ps {s : TwoCellScreen}
    (h : AdmissibleTwoCellScreen coreDensity haloDensity s) :
    1174/1000 * diracConstant < (1093136/1000000 : ℝ) ∧
    (1093136/1000000 : ℝ) < s.Y coreDensity haloDensity / Icloud := by
  obtain ⟨hD,hI,hi,hp⟩ := two_droplet_moments
  have hy : 3241777777/2125000000 ≤ s.Y coreDensity haloDensity := by
    rcases lt_or_ge (s.Y coreDensity haloDensity) Dcore with hlt | hge
    · obtain ⟨w,z,t,_,_,he,ht,hs⟩ := two_cell_compression h core_mass hp hlt
      change z^2 = Dcore*w at he
      change Dcore ≤ _ at ht
      change t ≤ 14*z+Dcore/100 at hs
      rw [hD] at he ht hs
      linarith only [ht,hs,he,sq_nonneg (z-7/150*(1299657/850000))]
    · linarith only [hge,hD]
  refine ⟨cPS_lt_gauge,(lt_div_iff₀ hi).2 (lt_of_lt_of_le ?_ hy)⟩
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  rw [mul_pow]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hI (by positivity)) (by norm_num)

end PerdewSunSchurPSD
