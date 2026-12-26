module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearRadialHartree
public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearHeatDual

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening
open OAI.CoulombAtom MeasureTheory Filter Slater Universal RealHamiltonian SublinearCoulomb
open scoped Topology Real ENNReal
noncomputable section
set_option maxHeartbeats 1000000
attribute [local irreducible] graphComponent graphFormVector fermionGraph E energy formEnergy

variable {N Z : ℕ} {t : ℝ}

def configLaw (F : fermionGraph N) : Measure (Configuration N) := ∑ s, spinMeasure F s

instance (F : fermionGraph N) : IsFiniteMeasure (configLaw F) := by
  unfold configLaw
  infer_instance

theorem config_ae (F : fermionGraph N) :
    ∀ᵐ x ∂configLaw F, (∀ i, x i ≠ 0) ∧ Function.Injective x :=
  ae_finsetSum_measure_iff.mpr fun _ _ =>
    (withDensity_absolutelyContinuous _ _).ae_le (configuration_ae_nonsingular N)

theorem config_int (F : fermionGraph N) (f : Configuration N → ℝ) :
    Integrable f (configLaw F) ↔ ∀ s, Integrable (fun x => f x * ‖graphComponent s none F x‖^2) := by
  simp only [configLaw,integrable_finsetSum_measure,Finset.mem_univ,true_implies,spin_integrable]

theorem config_integral {F : fermionGraph N} {f : Configuration N → ℝ}
    (h : Integrable f (configLaw F)) :
    (∫ x, f x ∂configLaw F) = weightedMass F f := by
  unfold configLaw at *
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp h)]
  simp only [spin_integral,weightedMass]

theorem config_mass {F : fermionGraph N} (hm : formMass (graphFormVector F) = 1) :
    (configLaw F).real Set.univ = 1 := by
  have h := config_integral (integrable_const (μ := configLaw F) (1:ℝ))
  rw [← hm]
  simpa only [integral_const,smul_eq_mul,mul_one,weightedMass,one_mul,graphFormVector_value_eq,
    formMass] using h

theorem config_one (F : fermionGraph N) {g : Space → ℝ} (hg : Measurable g)
    (hi : Integrable g (marginal F)) :
    Integrable (fun x => ∑ i, g (x i)) (configLaw F) ∧
    (∫ x, ∑ i, g (x i) ∂configLaw F) = ∫ y, g y ∂marginal F := by
  have hj s i := (integrable_map_measure hg.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp (integrable_finsetSum_measure.mp
      (integrable_finsetSum_measure.mp hi s (Finset.mem_univ _)) i (Finset.mem_univ _))
  have h s i := (spin_integrable F s (fun x => g (x i))).mp (hj s i)
  have ht : Integrable (fun x => ∑ i, g (x i)) (configLaw F) :=
    integrable_finsetSum _ fun i _ => (config_int _ _).mpr fun s => h s i
  exact ⟨ht,(config_integral ht).trans (marginal_integral F hg h).2.symm⟩

def pairKernel (i j : Fin N) (x : Configuration N) := 1 / ‖x i - x j‖

theorem pair_int (F : fermionGraph N) (i j : Fin N) :
    Integrable (pairKernel i j) (configLaw F) := by
  rw [config_int]
  intro s
  by_cases h : i = j
  · simp [pairKernel,h]
  simpa only [pairKernel,div_eq_mul_inv,one_mul,mul_comm] using graph_pair_integrable F s i j h

def repulsion (x : Configuration N) := (∑ i, ∑ j, pairKernel i j x) / 2

theorem repulsion_int (F : fermionGraph N) : Integrable repulsion (configLaw F) :=
  (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    pair_int F i j).div_const 2

private theorem symm_sum (g : Fin N → Fin N → ℝ) (he : ∀ i j, g i j = g j i)
    (hd : ∀ i, g i i = 0) :
    (∑ i, ∑ j, g i j) / 2 = ∑ i, ∑ j, if i < j then g i j else 0 := by
  let f := fun i j => if i < j then g i j else 0
  have ha i j : g i j = f i j + f j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h,h.not_gt]
    · simp [h,f,hd]
    · simp [f,h,h.not_gt,he i j]
  change _ = ∑ i, ∑ j, f i j
  simp only [ha,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i)]
  ring

theorem repulsion_mean (F : fermionGraph N) :
    (∫ x, repulsion x ∂configLaw F) = formRepulsion (graphFormVector F) := by
  have hi i j s := (config_int F _).mp (pair_int F i j) s
  rw [config_integral (repulsion_int F),weightedMass,formRepulsion]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [repulsion,div_mul_eq_mul_div,Finset.sum_mul,integral_div,graphFormVector_value_eq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j s)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j s)]
  simp only [pairKernel,one_div,inv_mul_eq_div]
  exact symm_sum (fun i j => ∫ x, ‖graphComponent s none F x‖ ^ 2 / ‖x i - x j‖)
    (fun i j => by simp only [norm_sub_rev]) (fun i => by simp)

theorem potential_measurable (ν : Measure Position) [IsFiniteMeasure ν] :
    Measurable (potential ν) :=
  (show Measurable (fun p : Position × Position => 1/‖p.2-p.1‖) by
    fun_prop).stronglyMeasurable.integral_prod_right'.measurable

theorem radial_mean {μ : Measure Position} [IsFiniteMeasure μ] (h : μ ≪ volume)
    (hi : Integrable (fun y => 1/‖y‖) μ) :
    (∫ x, potential (radialize μ) x ∂μ) = cross (radialize μ) (radialize μ) := by
  rw [← (shell_cross h hi).2, integral_prod _ (shell_cross h hi).1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [radial_newton h hi,radii,integral_map measurable_norm.aemeasurable
    (by apply Measurable.aestronglyMeasurable; fun_prop)]

def discrepancy (F : fermionGraph N) (δ : ℝ) (x : Configuration N) :=
  D (smear x δ) (radialize (marginal F))

theorem discrepancy_nonneg (F : fermionGraph N) {δ : ℝ} (hd : 0 < δ) (x : Configuration N) :
    0 ≤ discrepancy F δ x :=
  smear_radial_positive (marginal_ac F) (marginal_attraction F).1 _ hd

private theorem shell_meas {δ : ℝ} {g : Configuration N → Position → ℝ}
    (hg : Measurable (Function.uncurry g)) (i : Fin N) :
    Measurable (fun x => ∫ y, g x y ∂hpsSphere (x i) δ) := by
  have hm (x) : Measurable (g x) := hg.comp (measurable_const.prodMk measurable_id)
  have he (x : Configuration N) : (∫ y, g x y ∂hpsSphere (x i) δ) =
      ∫ z, g x (x i + δ • z) ∂sphereLaw :=
    integral_map (by fun_prop) (hm x).aestronglyMeasurable
  simp_rw [he]
  exact (hg.comp (measurable_fst.prodMk (show Measurable
    (fun p : Configuration N × Position => p.1 i + δ • p.2) by fun_prop))).stronglyMeasurable.integral_prod_right'.measurable

theorem discrepancy_meas (F : fermionGraph N) {δ : ℝ} (hd : 0 < δ) :
    Measurable (discrepancy F δ) := by
  have hb := radial_bound (marginal_ac F) (marginal_attraction F).1
  unfold discrepancy D
  have hself : Measurable (fun x : Configuration N => cross (smear x δ) (smear x δ)) := by
    simp_rw [smear_self _ hd]
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
    simp_rw [cross_potential (shell_bound _ hd),potential,hpsSphere_newton _ _ hd]
    exact shell_meas (g := fun x y => 1 / max δ ‖y-x j‖) (by unfold Function.uncurry; fun_prop) i
  have hcross : Measurable (fun x : Configuration N => cross (smear x δ) (radialize (marginal F))) := by
    simp_rw [smear_cross hb,cross_potential hb]
    exact Finset.measurable_fun_sum _ fun i _ => shell_meas
      (g := fun _ => potential _) ((potential_measurable _).comp measurable_snd) i
  exact ((hself.add measurable_const).sub (measurable_const.mul hcross)).div_const 2


theorem config_lower (F : fermionGraph N) {δ : ℝ} (hd : 0 < δ)
    (hm : formMass (graphFormVector F) = 1) :
    Integrable (discrepancy F δ) (configLaw F) ∧
    (∫ x, discrepancy F δ x ∂configLaw F) +
      cross (radialize (marginal F)) (radialize (marginal F)) / 2 ≤
    formRepulsion (graphFormVector F) + N/(2*δ) + δ * (attraction (marginal F))^2 := by
  let μ := marginal F
  let ν := radialize μ
  let A := attraction μ
  let c := N/(2*δ) + cross ν ν / 2
  let g := fun y => potential ν y - δ*A * (1/‖y‖)
  have ha := marginal_ac F
  have hi := (marginal_attraction F).1
  have hb := radial_bound ha hi
  have hg : Measurable g :=
    (potential_measurable ν).sub (measurable_const.mul (show Measurable (fun y : Position => 1 / ‖y‖) by fun_prop))
  obtain ⟨hs,he⟩ := config_one F hg ((potential_integrable hb).sub (hi.const_mul (δ*A)))
  have hu := ((repulsion_int F).add (integrable_const c)).sub hs
  have hu' : ∀ᵐ x ∂configLaw F, discrepancy F δ x ≤ repulsion x + c - ∑ i, g (x i) := by
    filter_upwards [config_ae F] with x hx
    have h₁ := smear_energy_le hx.2 hd
    have h₂ := smear_translation ha hi hx.1 hd
    dsimp only [discrepancy,D,repulsion,pairKernel,c,g,A,ν,μ]
    simp only [mul_one_div]
    linarith only [h₁,h₂]
  have hq := hu.mono_nonneg (discrepancy_meas F hd).aestronglyMeasurable
    (ae_of_all _ (discrepancy_nonneg F hd)) hu'
  refine ⟨hq,?_⟩
  have h := integral_mono_ae hq hu hu'
  change (∫ x, discrepancy F δ x ∂configLaw F) ≤
    ∫ x, repulsion x + c - ∑ i, g (x i) ∂configLaw F at h
  rw [integral_sub (show Integrable (fun x => repulsion x + c) (configLaw F) from
      (repulsion_int F).add (integrable_const c)) hs,
    integral_add (repulsion_int F) (integrable_const c),repulsion_mean,
    integral_const,smul_eq_mul,config_mass hm,he] at h
  dsimp only [g,ν,μ] at h
  rw [integral_sub (potential_integrable hb) (hi.const_mul _),radial_mean ha hi,
    integral_const_mul] at h
  dsimp only [c,A,ν,μ,attraction] at h ⊢
  linarith only [h]

structure State (Z N : ℕ) (t : ℝ) (F : fermionGraph N) : Prop where
  positive : 0 < t
  large : 180 ≤ t^2
  charge : t^18 = Z
  Zpos : 1 ≤ Z
  excess : Z < N
  cap : N ≤ 2*Z
  eigen : WeakEigen Z (E Z N) F
  threshold : E Z N ≤ E Z (N-1)
  ground : formEnergy Z (graphFormVector F) = E Z N
  mass : formMass (graphFormVector F) = 1
  nuclear : formNuclear (graphFormVector F) ≤ 4*t^24

variable {F : fermionGraph N}

theorem State.d_pos (h : State Z N t F) : 0 < d t := by
  have := h.positive
  unfold d
  positivity

theorem State.cost (h : State Z N t F) :
    N/(2*d t) + d t * attraction (marginal F)^2 ≤ K t := by
  have ht := h.positive
  have hn : (N:ℝ) ≤ 2*t^18 := by rw [h.charge]; exact_mod_cast h.cap
  rw [(marginal_attraction F).2]
  have he := add_le_add (div_le_div_of_nonneg_right hn (by have := h.d_pos; positivity : 0 ≤ 2*d t))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (formNuclear_nonneg _) h.nuclear 2) h.d_pos.le)
  exact he.trans_eq (by unfold d K; field_simp; ring)

theorem State.comparison (h : State Z N t F) {T : ℝ} {ν : Measure Position}
    (trial : E Z N ≤ T + radialV Z ν) :
    (∫ x, discrepancy F (d t) x ∂configLaw F) + radialV Z (marginal F) ≤
      radialV Z ν + T - formKinetic (graphFormVector F) + K t := by
  have he := h.ground
  rw [formEnergy_parts,← (marginal_attraction F).2] at he
  unfold radialV at trial ⊢
  linarith only [(config_lower F h.d_pos h.mass).2,h.cost,he,trial]

theorem State.trial (h : State Z N t F) {T : ℝ} {ν : Measure Position}
    (trial : E Z N ≤ T + radialV Z ν) :
    radialV Z (marginal F) ≤ radialV Z ν + T - formKinetic (graphFormVector F) + K t :=
  (le_add_of_nonneg_left (integral_nonneg (discrepancy_nonneg F h.d_pos))).trans (h.comparison trial)

theorem State.config (h : State Z N t F) :
    Integrable (discrepancy F (d t)) (configLaw F) ∧
    (∫ x, discrepancy F (d t) x ∂configLaw F) ≤ K t := by
  refine ⟨(config_lower F h.d_pos h.mass).1,?_⟩
  cases N with
  | zero => exact False.elim (Nat.not_lt_zero Z h.excess)
  | succ m => linarith only [h.comparison (ground_radial_hartree Z F h.mass)]

end
end AtomicIonization.Unconditional.Screening
