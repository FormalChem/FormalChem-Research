module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearRadialNewton

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening
open Universal MeasureTheory SublinearCoulomb
noncomputable section
set_option maxHeartbeats 1200000

variable {N : ℕ} {d : ℝ} {μ ν : Measure Position} {B : ℝ}

def smear (X : Fin N → Position) (d : ℝ) := ∑ i, hpsSphere (X i) d

instance (X : Fin N → Position) (d : ℝ) : IsFiniteMeasure (smear X d) := by
  unfold smear
  infer_instance

theorem smear_mass (X : Fin N → Position) (d : ℝ) : (smear X d).real Set.univ = N := by
  simp [smear,measureReal_def]

theorem shell_support (x : Position) (hd : 0 < d) :
    ∀ᵐ y ∂hpsSphere x d, ‖y-x‖ = d := by
  rw [hpsSphere,ae_map_iff (by fun_prop)
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [sphereLaw_unit] with y hy
  rw [add_sub_cancel_left,norm_smul,hy,Real.norm_of_nonneg hd.le,mul_one]

theorem shell_bound (x : Position) (hd : 0 < d) :
    BoundedPotential (hpsSphere x d) (1/d) := by
  refine ⟨fun z => hpsSphere_ae_ne x z hd,fun z => hpsSphere_potential_integrable x z hd,
    fun z => ?_⟩
  rw [potential,hpsSphere_newton _ _ hd]
  exact one_div_le_one_div_of_le hd (le_max_left _ _)

theorem shell_self (x : Position) (hd : 0 < d) :
    cross (hpsSphere x d) (hpsSphere x d) = 1/d := by
  rw [cross_potential (shell_bound x hd)]
  have he : ∀ᵐ y ∂hpsSphere x d, potential (hpsSphere x d) y = 1/d := by
    filter_upwards [shell_support x hd] with y hy
    rw [potential,hpsSphere_newton _ _ hd,hy,max_self]
  rw [integral_congr_ae he,integral_const]
  simp

theorem shell_self_energy (x : Position) (hd : 0 < d) :
    cross (hpsSphere x d) (hpsSphere x d) / 2 = 1/(2*d) := by
  rw [shell_self x hd]
  ring

theorem shell_pair_le {x y : Position} (hxy : x ≠ y) (hd : 0 < d) :
    cross (hpsSphere x d) (hpsSphere y d) ≤ 1/‖x-y‖ := by
  rw [cross_potential (shell_bound y hd)]
  exact hpsSphere_overlap hxy hd hd

theorem smear_bound (X : Fin N → Position) (hd : 0 < d) :
    BoundedPotential (smear X d) (N/d) := by
  unfold smear
  have hi (x : Position) (i : Fin N) :=
    hpsSphere_potential_integrable (X i) x hd
  refine ⟨fun x => ae_finsetSum_measure_iff.mpr fun i _ => hpsSphere_ae_ne _ x hd,
    fun x => integrable_finsetSum_measure.mpr fun i _ => hi x i, fun x => ?_⟩
  rw [potential,integral_finsetSum_measure (fun i _ => hi x i)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => (shell_bound (X i) hd).bound x
  simpa only [potential,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one_div] using h

theorem cross_symm (μ ν : Measure Position) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    cross μ ν = cross ν μ := by
  unfold cross
  rw [← integral_prod_swap (μ := μ) (ν := ν)]
  exact integral_congr_ae (ae_of_all _ fun p => by simp only [Prod.fst_swap,Prod.snd_swap,norm_sub_rev])

theorem smear_cross [IsFiniteMeasure ν] (hν : BoundedPotential ν B)
    (X : Fin N → Position) (d : ℝ) :
    cross (smear X d) ν = ∑ i, cross (hpsSphere (X i) d) ν := by
  simp_rw [cross_potential hν]
  exact integral_finsetSum_measure fun i _ => potential_integrable hν

theorem smear_self (X : Fin N → Position) (hd : 0 < d) :
    cross (smear X d) (smear X d) =
      ∑ i, ∑ j, cross (hpsSphere (X i) d) (hpsSphere (X j) d) := by
  rw [smear_cross (smear_bound X hd)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cross_symm,smear_cross (shell_bound (X i) hd)]
  exact Finset.sum_congr rfl fun j _ => cross_symm _ _

/-- No separation scale is needed for distinct point charges. -/
theorem smear_energy_le {X : Fin N → Position} (hX : Function.Injective X) (hd : 0 < d) :
    cross (smear X d) (smear X d) / 2 ≤
      (∑ i, ∑ j, 1/‖X i-X j‖) / 2 + N/(2*d) := by
  have h (i j : Fin N) : cross (hpsSphere (X i) d) (hpsSphere (X j) d) ≤
      1/‖X i-X j‖ + if i = j then 1/d else 0 := by
    by_cases he : i = j
    · simp [he,shell_self _ hd]
    rw [ite_eq_right he,add_zero]
    exact shell_pair_le (hX.ne he) hd
  rw [smear_self X hd]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem smear_finite [IsFiniteMeasure ν] (hν : BoundedPotential ν B)
    (X : Fin N → Position) (hd : 0 < d) : SublinearCoulomb.finite (smear X d) ν :=
  (smear_bound X hd).finite hν

theorem smear_positive [IsFiniteMeasure ν] (hν : BoundedPotential ν B)
    (X : Fin N → Position) (hd : 0 < d) : 0 ≤ D (smear X d) ν :=
  signed_positive (smear_finite hν X hd)

theorem smear_radial_positive [IsFiniteMeasure μ] (h : μ ≪ volume)
    (hi : Integrable (fun y => 1/‖y‖) μ) (X : Fin N → Position) (hd : 0 < d) :
    0 ≤ D (smear X d) (radialize μ) :=
  smear_positive (radial_bound h hi) X hd

/-- The comparison is valid for any finite diffuse competitor of bounded potential. -/
theorem smear_comparison [IsFiniteMeasure ν] (hν : BoundedPotential ν B)
    {X : Fin N → Position} (hX : Function.Injective X) (hd : 0 < d) :
    (∑ i, ∫ y, potential ν y ∂hpsSphere (X i) d) - cross ν ν / 2 - N/(2*d) ≤
      (∑ i, ∑ j, 1/‖X i-X j‖) / 2 := by
  have hp := smear_positive hν X hd
  unfold D at hp
  rw [smear_cross hν] at hp
  simp_rw [cross_potential hν] at hp ⊢
  linarith only [hp,smear_energy_le hX hd]

private theorem reciprocal_loss {x y z : ℝ} (hx : 0 < x) (hz : 0 < z) (hd : 0 < d)
    (hy : y ≤ x+d) (hy' : x ≤ y+d) :
    |1 / max x z - 1 / max y z| ≤ d / x * (1/z) := by
  have ha : 0 < max x z := hx.trans_le (le_max_left _ _)
  have hb : 0 < max y z := hz.trans_le (le_max_right _ _)
  have ht : max y z ≤ max x z + d :=
    max_le (hy.trans (by gcongr; exact le_max_left _ _))
      ((le_max_right _ _).trans (le_add_of_nonneg_right hd.le))
  have hp := mul_le_mul (le_max_left x z) (le_max_right y z) hz.le ha.le
  have hm := mul_le_mul_of_nonneg_left hp hd.le
  have hh := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr ht) (mul_pos hx hz).le
  have ht' : max x z ≤ max y z + d :=
    max_le (hy'.trans (by gcongr; exact le_max_left _ _))
      ((le_max_right _ _).trans (le_add_of_nonneg_right hd.le))
  have hh' := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr ht') (mul_pos hx hz).le
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith only [hm,hh,hh']

theorem translation_error [IsFiniteMeasure μ] (h : μ ≪ volume)
    (hi : Integrable (fun y => 1/‖y‖) μ) {x y : Position} (hx : x ≠ 0)
    (hd : 0 < d) (hy : ‖y-x‖ ≤ d) :
    |potential (radialize μ) x - potential (radialize μ) y| ≤ d * attraction μ / ‖x‖ := by
  have he (w : Position) :
      potential (radialize μ) w = ∫ z, 1 / max ‖w‖ ‖z‖ ∂μ := by
    rw [radial_newton h hi,radii,integral_map measurable_norm.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)]
  rw [he,he,← integral_sub (shell_integrable h hi x) (shell_integrable h hi y),
    show d * attraction μ / ‖x‖ = (d/‖x‖) * attraction μ by ring,
    attraction,← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
  have hh : ‖y‖ ≤ ‖x‖ + d := by linarith only [norm_sub_norm_le y x,hy]
  filter_upwards [h.ae_le (volume.ae_ne 0)] with z hz
  have hh' : ‖x‖ ≤ ‖y‖ + d := by
    linarith only [norm_sub_norm_le x y,hy,norm_sub_rev x y]
  rw [Real.norm_eq_abs]
  exact reciprocal_loss (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hz) hd hh hh'

theorem shell_translation [IsFiniteMeasure μ] (h : μ ≪ volume)
    (hi : Integrable (fun y => 1/‖y‖) μ) {x : Position} (hx : x ≠ 0) (hd : 0 < d) :
    potential (radialize μ) x - d * attraction μ / ‖x‖ ≤
      cross (hpsSphere x d) (radialize μ) := by
  rw [cross_potential (radial_bound h hi)]
  have hh : ∀ᵐ y ∂hpsSphere x d, potential (radialize μ) x - d * attraction μ / ‖x‖ ≤
      potential (radialize μ) y := by
    filter_upwards [shell_support x hd] with y hy
    linarith only [(abs_le.mp (translation_error h hi hx hd hy.le)).2]
  simpa using integral_mono_ae (integrable_const _) (potential_integrable (radial_bound h hi)) hh

theorem smear_translation [IsFiniteMeasure μ] (h : μ ≪ volume)
    (hi : Integrable (fun y => 1/‖y‖) μ) {X : Fin N → Position}
    (hx : ∀ i, X i ≠ 0) (hd : 0 < d) :
    (∑ i, (potential (radialize μ) (X i) - d * attraction μ / ‖X i‖)) ≤
      cross (smear X d) (radialize μ) := by
  rw [smear_cross (radial_bound h hi)]
  exact Finset.sum_le_sum fun i _ => shell_translation h hi (hx i) hd

end
end AtomicIonization.Unconditional.Screening
