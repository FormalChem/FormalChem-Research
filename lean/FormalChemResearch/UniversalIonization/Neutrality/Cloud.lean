module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearConfig
public import FormalChemResearch.UniversalIonization.Neutrality.ShellKernel

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening.Adaptive
open OAI.CoulombAtom Universal MeasureTheory SublinearCoulomb
open scoped Real
noncomputable section
set_option maxHeartbeats 1200000

variable {N : ℕ} {Z B : ℝ} {ν : Measure Position} [IsFiniteMeasure ν]

-- The value at the nucleus only fixes a measurable representative.
def shellRadius (Z : ℝ) (y : Position) := if y = 0 then 1 else radius Z ‖y‖
def cloud (Z : ℝ) (X : Configuration N) :=
  ∑ i, hpsSphere (X i) (shellRadius Z (X i))

instance (Z : ℝ) (X : Configuration N) : IsFiniteMeasure (cloud Z X) := by
  unfold cloud
  infer_instance

theorem shellRadius_pos (hz : 0 < Z) (y : Position) : 0 < shellRadius Z y := by
  unfold shellRadius
  split
  · exact zero_lt_one
  next hy => exact radius_pos hz (norm_pos_iff.mpr hy)

theorem shellRadius_meas (Z : ℝ) : Measurable (shellRadius Z) := by
  unfold shellRadius radius
  exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)

theorem cloud_bound (hz : 0 < Z) (X : Configuration N) :
    BoundedPotential (cloud Z X) (∑ i, 1/shellRadius Z (X i)) := by
  unfold cloud
  have hi (x : Position) (i : Fin N) :=
    hpsSphere_potential_integrable (X i) x (shellRadius_pos hz (X i))
  refine ⟨fun x => ae_finsetSum_measure_iff.mpr fun i _ =>
    hpsSphere_ae_ne _ x (shellRadius_pos hz (X i)),
    fun x => integrable_finsetSum_measure.mpr fun i _ => hi x i, fun x => ?_⟩
  rw [potential,integral_finsetSum_measure (fun i _ => hi x i)]
  exact Finset.sum_le_sum fun i _ => (shell_bound (X i) (shellRadius_pos hz _)).bound x

theorem cloud_cross (hν : BoundedPotential ν B) (Z : ℝ) (X : Configuration N) :
    cross (cloud Z X) ν = ∑ i, cross (hpsSphere (X i) (shellRadius Z (X i))) ν := by
  simp_rw [cross_potential hν]
  exact integral_finsetSum_measure fun i _ => potential_integrable hν

theorem cloud_self (hz : 0 < Z) (X : Configuration N) :
    cross (cloud Z X) (cloud Z X) =
      ∑ i, ∑ j, cross (hpsSphere (X i) (shellRadius Z (X i)))
        (hpsSphere (X j) (shellRadius Z (X j))) := by
  rw [cloud_cross (cloud_bound hz X)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cross_symm,cloud_cross (shell_bound (X i) (shellRadius_pos hz _))]
  exact Finset.sum_congr rfl fun j _ => cross_symm _ _

theorem cloud_energy (hz : 0 < Z) {X : Configuration N} (hX : Function.Injective X) :
    cross (cloud Z X) (cloud Z X) / 2 ≤ repulsion X + ∑ i, 1/(2*shellRadius Z (X i)) := by
  have h (i j : Fin N) :
      cross (hpsSphere (X i) (shellRadius Z (X i))) (hpsSphere (X j) (shellRadius Z (X j))) ≤
        pairKernel i j X + if i = j then 1/shellRadius Z (X i) else 0 := by
    by_cases he : i = j
    · simp [he,shell_self _ (shellRadius_pos hz _),pairKernel]
    rw [ite_eq_right he,add_zero,cross_potential (shell_bound _ (shellRadius_pos hz _))]
    exact hpsSphere_overlap (hX.ne he) (shellRadius_pos hz _) (shellRadius_pos hz _)
  rw [cloud_self hz]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hs
  refine (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [add_div,repulsion,Finset.sum_div (f := fun i => 1/shellRadius Z (X i))]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

def loss (Z : ℝ) (ν : Measure Position) (y : Position) :=
  potential ν y - cross (hpsSphere y (shellRadius Z y)) ν

theorem loss_le (hz : 0 < Z) (hν : BoundedPotential ν B)
    {ρ : Position → ℝ} (hi : Integrable ρ) (hp : ∀ y, 0 ≤ ρ y) (he : ν = fromDensity ρ)
    (hρ : ∀ᵐ z ∂volume, ρ z ≤ Coherent.tfDensity * (Z/‖z‖) * √(Z/‖z‖))
    {y : Position} (hy : y ≠ 0) : loss Z ν y ≤ mismatchCap Z ‖y‖ := by
  let d := radius Z ‖y‖
  have hd : 0 < d := radius_pos hz (norm_pos_iff.mpr hy)
  have hb := shell_bound y hd
  have hk : Integrable (fun z => lossKernel d ‖z-y‖) ν :=
    ((hν.integrable y).sub (potential_integrable hb)).congr
      ((hν.diffuse y).mono fun z hn => (loss_eq y z hn hd).1)
  have hv : loss Z ν y = ∫ z, lossKernel d ‖z-y‖ ∂ν := by
    rw [loss,shellRadius,ite_eq_right hy,cross_symm,cross_potential hb,potential,
      ← integral_sub (hν.integrable y) (potential_integrable hb)]
    exact integral_congr_ae ((hν.diffuse y).mono fun z hn => (loss_eq y z hn hd).1)
  rw [hv,he,fromDensity_integral hi hp]
  rw [he,fromDensity_int hi hp] at hk
  exact density_loss hz hρ y hy hk

def offset (ν : Measure Position) (X : Configuration N) :=
  repulsion X + cross ν ν/2 - ∑ i, potential ν (X i)

theorem cloud_newton (hz : 0 < Z) (hν : BoundedPotential ν B)
    {X : Configuration N} (h0 : ∀ i, X i ≠ 0) (hX : Function.Injective X) :
    D (cloud Z X) ν ≤ offset ν X +
      shellCost Z (fun i => ‖X i‖) (fun i => loss Z ν (X i)) := by
  have hr (i) : radius Z ‖X i‖ = shellRadius Z (X i) := by simp [shellRadius,h0 i]
  unfold D offset shellCost loss
  rw [cloud_cross hν]
  simp only [hr,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linarith only [cloud_energy hz hX]

theorem cloud_meas (hz : 0 < Z) (hν : BoundedPotential ν B) :
    Measurable (fun X : Configuration N => D (cloud Z X) ν) := by
  have shell {g : Configuration N → Position → ℝ} (hg : Measurable (Function.uncurry g))
      (i : Fin N) :
      Measurable (fun X => ∫ y, g X y ∂hpsSphere (X i) (shellRadius Z (X i))) := by
    have hm (X) : Measurable (g X) := hg.comp (measurable_const.prodMk measurable_id)
    have he (X : Configuration N) : (∫ y, g X y ∂hpsSphere (X i) (shellRadius Z (X i))) =
        ∫ z, g X (X i + shellRadius Z (X i) • z) ∂sphereLaw :=
      integral_map (by fun_prop) (hm X).aestronglyMeasurable
    simp_rw [he]
    have hd := shellRadius_meas Z
    exact (hg.comp (measurable_fst.prodMk (show Measurable
      (fun p : Configuration N × Position => p.1 i + shellRadius Z (p.1 i) • p.2)
      by fun_prop))).stronglyMeasurable.integral_prod_right'.measurable
  have hself : Measurable (fun X : Configuration N => cross (cloud Z X) (cloud Z X)) := by
    simp_rw [cloud_self hz]
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
    simp_rw [cross_potential (shell_bound _ (shellRadius_pos hz _)),potential,
      hpsSphere_newton _ _ (shellRadius_pos hz _)]
    have hd := shellRadius_meas Z
    exact shell (g := fun X y => 1/max (shellRadius Z (X j)) ‖y-X j‖)
      (by unfold Function.uncurry; fun_prop) i
  have hcross : Measurable (fun X : Configuration N => cross (cloud Z X) ν) := by
    simp_rw [cloud_cross hν,cross_potential hν]
    exact Finset.measurable_fun_sum _ fun i _ => shell
      (g := fun _ => potential ν) ((potential_measurable ν).comp measurable_snd) i
  exact ((hself.add measurable_const).sub (measurable_const.mul hcross)).div_const 2

end
end AtomicIonization.Unconditional.Screening.Adaptive
