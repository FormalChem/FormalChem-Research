import Stage8N2Sharp.TrialIntegrals
import Stage8N2Sharp.VariationalSets

open PerdewSunSchurPSD MeasureTheory Real
noncomputable section
namespace Stage8N2Sharp.Radial
set_option maxHeartbeats 900000

theorem sample_moment_int : Integrable fun x => sample x^(4/3:ℝ) := by
  rw [sample_pow]
  exact radialBall_integrable (Poly.cont g) _

theorem sample_mass_pos : 0 < ∫ x, sample x := by
  rw [sample_mass]
  unfold A
  positivity

theorem sample_unit : UnitDensity (normalize sample) :=
  normalize_unit sample_nonneg sample_int sample_mass_pos sample_moment_int

theorem sample_hartree : hartreeEnergy sample = 8*π^2*D0 := by
  have hd := schur_hartree_of_moment _ sample_nonneg sample_int sample_moment_int
  unfold hartreeEnergy coulombPair
  rw [Measure.volume_eq_prod,integral_prod _ hd]
  simpa only [mul_assoc] using sample_energy

theorem ratio_cube :
    (hartreeEnergy (normalize sample) / densityMoment (normalize sample)) ^ 3 =
      π*D0^3/(2*A^2*B^3) := by
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  rw [normalize_energy,normalize_moment sample_nonneg sample_mass_pos,
    sample_hartree,sample_mass,show densityMoment sample = _ from sample_moment,
    div_pow,mul_pow ((4*π*A)⁻¹ ^ (4/3:ℝ)),← Real.rpow_mul_natCast (by positivity : 0 ≤ (4*π*A)⁻¹)]
  norm_num
  field_simp
  ring

theorem trial_lower :
    (1091817185:ℝ)/1000000000 < hartreeEnergy (normalize sample) / densityMoment (normalize sample) := by
  have h : ((1091817185:ℝ)/1000000000)^3 <
      (hartreeEnergy (normalize sample) / densityMoment (normalize sample))^3 := by
    rw [ratio_cube]
    have ha : 0 < A := by unfold A; positivity
    have hb : 0 < B := by unfold B; positivity
    have hd : 0 < D0 := by unfold D0; positivity
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right Real.pi_gt_d20.le (pow_nonneg hd.le 3)) (by positivity))
    norm_num [A,B,D0]
  exact (show Odd (3:ℕ) by decide).strictMono_pow.lt_iff_lt.mp h

end Stage8N2Sharp.Radial
