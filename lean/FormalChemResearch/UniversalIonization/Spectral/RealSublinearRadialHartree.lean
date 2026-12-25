module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearRotTrial
public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearLayerCake

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening
open OAI.CoulombAtom MeasureTheory Filter Slater Rotation Universal RealHamiltonian SublinearCoulomb
open scoped Topology
noncomputable section
set_option maxHeartbeats 420000
attribute [local irreducible] E

theorem haar_diagonal_count {M : ℕ} (hM : 0 < M) (a b : ℝ) :
    ((M : ℝ)⁻¹)^2 * (∑ i : Fin M, ∑ j : Fin M, if i = j then a else b) =
      (1 - (M : ℝ)⁻¹)*b + (M : ℝ)⁻¹*a := by
  have eq (i j : Fin M) :
      (if i = j then a else b) = (if i = j then a-b else 0) + b := by
    split <;> ring
  simp only [eq,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem haar_limit {e t a b : ℝ} (h : ∀ m : ℕ, 0 < m →
    e ≤ t + ((1-(m:ℝ)⁻¹)*b + (m:ℝ)⁻¹*a)/2) : e ≤ t + b/2 := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    tendsto_natCast_atTop_atTop
  have hh := (((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul_const b).add (ht.mul_const a)
  simpa using ge_of_tendsto ((hh.div_const 2).const_add t)
    ((eventually_gt_atTop 0).mono fun m hm => h m hm)


open ProbabilityTheory
variable {M : ℕ} {μ : Measure Position}

abbrev trialLaw (M : ℕ) : Measure (Fin M → G) := Measure.pi fun _ => law

theorem rotation_pair_law {i j : Fin M} (h : i ≠ j) :
    (trialLaw M).map (fun R => (R i,R j)) = law.prod law := by
  have hI : iIndepFun (fun k (R : Fin M → G) => R k) (trialLaw M) :=
    iIndepFun_pi (μ := fun _ => law) (X := fun _ => id) (fun _ => aemeasurable_id)
  have he := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).mp (hI.indepFun h)
  have hm (k : Fin M) : (trialLaw M).map (fun R => R k) = law :=
    (measurePreserving_eval (fun _ => law) k).map_eq
  rwa [hm i,hm j] at he

def rotatedKernel (p : Position × Position) (a : G × G) :=
  1 / ‖act a.2 p.2 - act a.1 p.1‖

theorem rotatedKernel_meas : Measurable (Function.uncurry rotatedKernel) := by
  unfold Function.uncurry rotatedKernel
  exact measurable_const.div (((continuous_action.comp
    (continuous_snd.snd.prodMk continuous_fst.snd)).sub
      (continuous_action.comp (continuous_snd.fst.prodMk continuous_fst.fst))).norm.measurable)

theorem rotatedKernel_meas_pair (p : Position × Position) : Measurable (rotatedKernel p) := by
  unfold rotatedKernel
  exact measurable_const.div (((continuous_orbit p.2).comp continuous_snd).sub
    ((continuous_orbit p.1).comp continuous_fst)).norm.measurable

theorem pair_law_mean (p : Position × Position) (hp : p.2 ≠ 0) :
    (∫ a, rotatedKernel p a ∂law.prod law) = 1 / max ‖p.1‖ ‖p.2‖ := by
  have he (a : G) : (∫ b, rotatedKernel p (a,b) ∂law) = 1 / max ‖p.1‖ ‖p.2‖ := by
    simp only [rotatedKernel]
    rw [shell_average _ hp,norm_act]
  have hi : Integrable (rotatedKernel p) (law.prod law) := by
    refine (integrable_prod_iff (rotatedKernel_meas_pair p).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine ae_of_all _ fun a => nonzeroIntegrable ?_
      rw [he]
      exact one_div_pos.mpr ((norm_pos_iff.mpr hp).trans_le (le_max_right _ _))
    have hpos (a : G × G) : 0 ≤ rotatedKernel p a := by unfold rotatedKernel; positivity
    simp only [Real.norm_of_nonneg (hpos _),he]
    exact integrable_const _
  rw [integral_prod _ hi]
  simp [he]

def kernelTrial (i j : Fin M) (p : Position × Position) (R : Fin M → G) :=
  rotatedKernel p (R i,R j)

theorem kernelTrial_mean (i j : Fin M) (p : Position × Position) (hp : p.2 ≠ 0) :
    (∫ R, kernelTrial i j p R ∂trialLaw M) =
      if i = j then kernel p else 1 / max ‖p.1‖ ‖p.2‖ := by
  by_cases h : i = j
  · subst j
    have he (R : Fin M → G) : kernelTrial i i p R = kernel p := by
      change 1 / ‖(R i).val p.2 - (R i).val p.1‖ = 1 / ‖p.1-p.2‖
      rw [← map_sub,Unitary.norm_map,norm_sub_rev]
    simp [he]
  have hm : Measurable (fun R : Fin M → G => (R i,R j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  rw [ite_eq_right h,← pair_law_mean p hp,← rotation_pair_law h,
    integral_map hm.aemeasurable (rotatedKernel_meas_pair p).aestronglyMeasurable]
  rfl

theorem shell_cross [IsFiniteMeasure μ] (h : μ ≪ volume)
    (hi : Integrable (fun y => 1 / ‖y‖) μ) :
    Integrable (fun p : Position × Position => 1 / max ‖p.1‖ ‖p.2‖) (μ.prod μ) ∧
    (∫ p : Position × Position, 1 / max ‖p.1‖ ‖p.2‖ ∂μ.prod μ) =
      cross (radialize μ) (radialize μ) := by
  have hint : Integrable (fun p : Position × Position => 1 / max ‖p.1‖ ‖p.2‖) (μ.prod μ) := by
    refine (integrable_prod_iff (by apply Measurable.aestronglyMeasurable; fun_prop)).mpr
      ⟨ae_of_all _ (shell_integrable h hi),?_⟩
    have hdom (x : Position) : (∫ y, ‖1 / max ‖x‖ ‖y‖‖ ∂μ) =
        potential (radialize μ) x := by
      rw [radial_newton h hi,radii,integral_map measurable_norm.aemeasurable
        (by apply Measurable.aestronglyMeasurable; fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun _ => Real.norm_of_nonneg (by positivity))
    simp_rw [hdom]
    exact potential_integrable (radial_bound h hi)
  refine ⟨hint,?_⟩
  rw [integral_prod _ hint,cross_potential (radial_bound h hi)]
  let g := fun a => ∫ s, 1 / max a s ∂radii μ
  have hg : Measurable g := (show Measurable (fun p : ℝ × ℝ =>
    1 / max p.1 p.2) by fun_prop).stronglyMeasurable.integral_prod_right'.measurable
  have ht (ρ : Measure Position) : (∫ x, potential (radialize μ) x ∂ρ) = ∫ a, g a ∂radii ρ := by
    rw [radii,integral_map measurable_norm.aemeasurable hg.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ (radial_newton h hi))
  rw [ht,radii_radialize,← ht μ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [radial_newton h hi,radii,integral_map measurable_norm.aemeasurable
    (by apply Measurable.aestronglyMeasurable; fun_prop)]


def trialPair (μ : Measure Position) (i j : Fin M) (R : Fin M → G) :=
  ∫ p, kernelTrial i j p R ∂μ.prod μ

theorem kernelTrial_meas (i j : Fin M) : Measurable (Function.uncurry (kernelTrial i j)) := by
  let X := (Position × Position) × (Fin M → G)
  have ev (k : Fin M) : Measurable (fun p : X => p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  have fst : Measurable (fun p : X => act (p.2 i) p.1.1) :=
    continuous_action.measurable.comp ((ev i).prodMk measurable_fst.fst)
  have snd : Measurable (fun p : X => act (p.2 j) p.1.2) :=
    continuous_action.measurable.comp ((ev j).prodMk measurable_fst.snd)
  exact measurable_const.div (snd.sub fst).norm

theorem trialPair_mean [IsFiniteMeasure μ] (h : μ ≪ volume)
    (hi : Integrable (fun y => 1 / ‖y‖) μ) (hd : Integrable kernel (μ.prod μ)) (i j : Fin M) :
    Integrable (trialPair μ i j) (trialLaw M) ∧
      (∫ R, trialPair μ i j R ∂trialLaw M) =
        if i = j then cross μ μ else cross (radialize μ) (radialize μ) := by
  obtain ⟨hr,he⟩ := shell_cross h hi
  have hx : ∀ᵐ p : Position × Position ∂μ.prod μ, p.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (h.ae_le (volume.ae_ne 0))
  have hy : ∀ᵐ p : Position × Position ∂μ.prod μ, p.1 ≠ p.2 :=
    (Measure.ae_prod_iff_ae_ae (p := fun p : Position × Position => p.1 ≠ p.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
      (ae_of_all _ fun x => by filter_upwards [h.ae_le (volume.ae_ne x)] with y hy using hy.symm)
  have hh : Integrable (Function.uncurry (kernelTrial i j)) ((μ.prod μ).prod (trialLaw M)) := by
    have hm : Measurable (Function.uncurry (kernelTrial i j)) := kernelTrial_meas i j
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [hx,hy] with p hp hq
      apply nonzeroIntegrable
      change 0 < ∫ R, kernelTrial i j p R ∂trialLaw M
      rw [kernelTrial_mean i j p hp]
      split
      · exact one_div_pos.mpr (norm_sub_pos_iff.mpr hq)
      exact one_div_pos.mpr ((norm_pos_iff.mpr hp).trans_le (le_max_right _ _))
    have hz (p) (R) : 0 ≤ kernelTrial i j p R := by
      unfold kernelTrial rotatedKernel
      positivity
    have hb : Integrable (fun p : Position × Position =>
        if i = j then kernel p else 1 / max ‖p.1‖ ‖p.2‖) (μ.prod μ) := by
      by_cases e : i = j
      · simpa only [e,ite_true] using hd
      simpa only [ite_eq_right e] using hr
    refine hb.congr ?_
    filter_upwards [hx] with p hp
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (hz _ _),
      kernelTrial_mean i j p hp]
  refine ⟨hh.integral_prod_right,?_⟩
  unfold trialPair
  rw [← integral_integral_swap hh]
  have ht : (fun p => ∫ R, kernelTrial i j p R ∂trialLaw M) =ᵐ[μ.prod μ]
      (fun p => if i = j then kernel p else 1 / max ‖p.1‖ ‖p.2‖) :=
    hx.mono fun p hp => kernelTrial_mean i j p hp
  rw [integral_congr_ae ht]
  by_cases e : i = j
  · simp only [e,ite_true]; rfl
  simpa only [ite_eq_right e] using he

def productEnergy (μ : Measure Position) (R : Fin M → G) :=
  (M : ℝ)⁻¹^2 * ∑ i, ∑ j, trialPair μ i j R

theorem haar_product_energy [IsFiniteMeasure μ] (h : μ ≪ volume)
    (hi : Integrable (fun y => 1 / ‖y‖) μ) (hd : Integrable kernel (μ.prod μ))
    (hM : 0 < M) :
    Integrable (productEnergy μ) (trialLaw M) ∧
      (∫ R, productEnergy μ R ∂trialLaw M) =
        (1-(M:ℝ)⁻¹)*cross (radialize μ) (radialize μ) + (M:ℝ)⁻¹*cross μ μ := by
  have ht (i : Fin M) := integrable_finsetSum Finset.univ fun j _ =>
    (trialPair_mean h hi hd i j).1
  refine ⟨(integrable_finsetSum _ fun i _ => ht i).const_mul _,?_⟩
  unfold productEnergy
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => ht i),
    ← haar_diagonal_count hM]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (trialPair_mean h hi hd i j).1)]
  exact Finset.sum_congr rfl fun j _ => (trialPair_mean h hi hd i j).2

theorem haar_hartree_limit [IsFiniteMeasure μ] (h : μ ≪ volume)
    (hi : Integrable (fun y => 1 / ‖y‖) μ) (hd : Integrable kernel (μ.prod μ))
    (Z N : ℕ) (T : ℝ)
    (he : ∀ m : ℕ, 0 < m → ∀ R : Fin m → G,
      E Z N ≤ T + productEnergy μ R / 2 - Z * attraction μ) :
    E Z N ≤ T + radialV Z μ := by
  have hh : E Z N ≤ T - Z * attraction μ + cross (radialize μ) (radialize μ)/2 := by
    apply haar_limit (a := cross μ μ)
    intro m hm
    obtain ⟨ha,hb⟩ := haar_product_energy h hi hd hm
    have hx := integral_mono (integrable_const (μ := trialLaw m) (E Z N))
      ((integrable_const (T - Z * attraction μ)).fun_add (ha.div_const 2))
      (fun R => (he m hm R).trans_eq (by ring))
    simpa only [integral_const,probReal_univ,one_smul,integral_add (integrable_const _) (ha.div_const 2),
      integral_div,hb] using hx
  exact hh.trans_eq (by unfold radialV; ring)


variable {ι : Type} [Fintype ι]

def fromDensity (ρ : Position → ℝ) : Measure Position :=
  volume.withDensity fun x => ENNReal.ofReal (ρ x)

theorem fromDensity_integral {ρ : Position → ℝ} (hm : Integrable ρ)
    (hp : ∀ x, 0 ≤ ρ x) (f : Position → ℝ) :
    (∫ x, f x ∂fromDensity ρ) = ∫ x, ρ x * f x := by
  rw [fromDensity,integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]

theorem fromDensity_int {ρ : Position → ℝ} (hm : Integrable ρ)
    (hp : ∀ x, 0 ≤ ρ x) (f : Position → ℝ) :
    Integrable f (fromDensity ρ) ↔ Integrable (fun x => ρ x * f x) := by
  rw [fromDensity,integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]

theorem fromDensity_finite {ρ : Position → ℝ} (hm : Integrable ρ)
    (hp : ∀ x, 0 ≤ ρ x) : IsFiniteMeasure (fromDensity ρ) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  rw [fromDensity_int hm hp]
  simpa only [mul_one] using hm

theorem fromDensity_pair {ρ : Position → ℝ} (hm : Integrable ρ)
    (hp : ∀ x, 0 ≤ ρ x) (f : Position × Position → ℝ) :
    (Integrable f ((fromDensity ρ).prod (fromDensity ρ)) ↔
      Integrable (fun p => ρ p.1 * ρ p.2 * f p)) ∧
    (∫ p, f p ∂(fromDensity ρ).prod (fromDensity ρ)) =
      ∫ p, ρ p.1 * ρ p.2 * f p := by
  have ha := hm.aemeasurable.ennreal_ofReal
  let g := fun p : Position × Position => ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2)
  have hg : AEMeasurable g ((volume : Measure Position).prod volume) :=
    (ha.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (ha.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have ht : ∀ᵐ p ∂(volume : Measure Position).prod volume, g p < ⊤ :=
    ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [fromDensity,prod_withDensity₀ ha ha,Measure.volume_eq_prod,
    integrable_withDensity_iff_integrable_smul₀' hg ht,
    integral_withDensity_eq_integral_toReal_smul₀ hg ht]
  simp only [g,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp _),smul_eq_mul,and_self,iff_self]

theorem frame_nonneg (u : Fin 2 → ι → Orbital) (x) : 0 ≤ frameDensity u x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frame_integrable {u : Fin 2 → ι → Orbital} (hu : ∀ s i, Regular (u s i)) :
    Integrable (frameDensity u) :=
  integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun i _ => (hu s i).mem.integrable_sq

theorem average_integral {ρ : Position → ℝ} (hi : Integrable ρ) (R : Fin M → G) (hM : 0 < M) :
    (∫ x, averageDensity R ρ x) = ∫ x, ρ x := by
  unfold averageDensity
  have ht (i) : Integrable (fun x => ρ (act (R i) x)) :=
    (mp (R i)).integrable_comp_of_integrable hi
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => ht i)]
  simp only [act_integral,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,inv_mul_cancel₀ (by positivity : (M:ℝ) ≠ 0),one_mul]

theorem average_nuclear {ρ : Position → ℝ} (hi : Integrable (fun x => ρ x / ‖x‖))
    (R : Fin M → G) (hM : 0 < M) :
    (∫ x, averageDensity R ρ x / ‖x‖) = ∫ x, ρ x / ‖x‖ := by
  have he (x) : averageDensity R ρ x / ‖x‖ = averageDensity R (fun y => ρ y / ‖y‖) x := by
    simp only [averageDensity,norm_act,Finset.sum_div,mul_div_assoc]
  simp_rw [he]
  exact average_integral hi R hM

def pairIntegrand (ρ : Position → ℝ) (a b : G) (p : Position × Position) :=
  ρ (act a p.1) * ρ (act b p.2) / ‖p.1-p.2‖

theorem frame_pair_integrable {u : Fin 2 → ι → Orbital} (hu : ∀ s i, Regular (u s i))
    (a b : G) : Integrable (pairIntegrand (frameDensity u) a b) := by
  let v (g : G) (i : Fin 2 × ι) := rotOrb g (u i.1 i.2)
  have he (p) : pairIntegrand (frameDensity u) a b p =
      ∑ i, ∑ j, directIntegrand (v a i) (v b j) p := by
    have hv (g : G) (x : Space) :
        frameDensity u (act g x) = ∑ i, (v g i).f x * (v g i).f x := by
      simp only [frameDensity,Fintype.sum_prod_type,v,rotOrb,sq]
    simp only [pairIntegrand,hv,Finset.sum_mul_sum,Finset.sum_div,Slater.directIntegrand]
  rw [funext he]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    direct_integrable ((hu _ _).rot a) ((hu _ _).rot b)


theorem trialPair_pullback {ρ : Position → ℝ} (hi : Integrable ρ) (hp : ∀ x, 0 ≤ ρ x)
    (i j : Fin M) (R : Fin M → G) :
    trialPair (fromDensity ρ) i j R =
      ∫ p, pairIntegrand ρ (R i)⁻¹ (R j)⁻¹ p := by
  let e (k) := (Unitary.linearIsometryEquiv (R k)).toHomeomorph.toMeasurableEquiv
  have he (k) : MeasurePreserving (e k) volume volume := mp _
  have hm : MeasurePreserving ((e i).prodCongr (e j)) volume volume := (he i).prod (he j)
  rw [trialPair,(fromDensity_pair hi hp _).2,
    ← hm.integral_comp' (pairIntegrand ρ (R i)⁻¹ (R j)⁻¹)]
  have hx (k : Fin M) (x : Position) : act (R k)⁻¹ (act (R k) x) = x :=
    (Unitary.linearIsometryEquiv (R k)).symm_apply_apply x
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  change ρ p.1 * ρ p.2 * (1 / ‖act (R j) p.2 - act (R i) p.1‖) =
    ρ (act (R i)⁻¹ (act (R i) p.1)) * ρ (act (R j)⁻¹ (act (R j) p.2)) /
      ‖act (R i) p.1 - act (R j) p.2‖
  rw [hx,hx,norm_sub_rev,mul_one_div]

theorem productEnergy_eq {u : Fin 2 → ι → Orbital} (hu : ∀ s i, Regular (u s i))
    (R : Fin M → G) :
    productEnergy (fromDensity (frameDensity u)) R =
      coulomb (averageDensity (fun i => (R i)⁻¹) (frameDensity u))
        (averageDensity (fun i => (R i)⁻¹) (frameDensity u)) := by
  let f := fun i j => pairIntegrand (frameDensity u) (R i)⁻¹ (R j)⁻¹
  have hi (i j) : Integrable (f i j) := frame_pair_integrable hu _ _
  have he (i : Fin M) : (∑ j, trialPair (fromDensity (frameDensity u)) i j R) =
      ∫ p, ∑ j, f i j p := by
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact Finset.sum_congr rfl fun j _ => trialPair_pullback (frame_integrable hu)
      (frame_nonneg u) i j R
  unfold productEnergy coulomb
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [f,pairIntegrand,averageDensity,← Finset.sum_div,← Finset.sum_mul_sum]
  ring

theorem radial_finite_hartree (Z N : ℕ) (u : Fin 2 → ι → Orbital)
    (hu : ∀ s i, Regular (u s i)) (hp : ∀ s, Contractive (u s))
    (hn : (∫ x, frameDensity u x) ≤ N) :
    E Z N ≤ frameT u + radialV Z (fromDensity (frameDensity u)) := by
  have hρ := frame_integrable hu
  have hpos := frame_nonneg u
  have := fromDensity_finite hρ hpos
  obtain ⟨hd,ha,_⟩ := finite_hartree Z N u hu hp hn
  refine haar_hartree_limit (μ := fromDensity (frameDensity u))
    (withDensity_absolutelyContinuous _ _) ?hi ?hd Z N (frameT u) ?_
  case hi =>
    rw [fromDensity_int hρ hpos]
    simpa only [mul_one_div] using ha
  case hd =>
    rw [(fromDensity_pair hρ hpos kernel).1]
    simp only [kernel,mul_one_div]
    exact hd
  · intro m hm R
    let S := fun i => (R i)⁻¹
    have ht : (∫ x, frameDensity (rotTrial S u) x) ≤ N := by
      rw [rotTrial_density,average_integral hρ S hm]
      exact hn
    have hb := (finite_hartree Z N _ (rotTrial_reg hu S) (rotTrial_contractive hp S hm) ht).2.2
    rw [rotTrial_kinetic hu S hm,rotTrial_density,average_nuclear ha S hm] at hb
    rw [productEnergy_eq hu,attraction,fromDensity_integral hρ hpos]
    simp only [mul_one_div]
    exact hb



theorem radial_direct_mono {ρ σ : Position → ℝ} (hr : Integrable ρ) (hs : Integrable σ)
    (hp : ∀ x, 0 ≤ ρ x) (hq : ∀ x, 0 ≤ σ x) (hle : ρ ≤ᵐ[volume] σ)
    (ha : Integrable (fun x => σ x / ‖x‖)) :
    cross (radialize (fromDensity ρ)) (radialize (fromDensity ρ)) ≤
      cross (radialize (fromDensity σ)) (radialize (fromDensity σ)) := by
  have hs' : IsFiniteMeasure (fromDensity σ) := fromDensity_finite hs hq
  have hr' : IsFiniteMeasure (fromDensity ρ) := fromDensity_finite hr hp
  have har : Integrable (fun x => ρ x / ‖x‖) := by
    refine ha.mono_nonneg (by simp only [div_eq_mul_inv]; exact hr.aestronglyMeasurable.mul (show Measurable (fun x : Space => ‖x‖⁻¹) by fun_prop).aestronglyMeasurable)
      (ae_of_all _ fun x => div_nonneg (hp _) (norm_nonneg _)) ?_
    filter_upwards [hle] with x hx using div_le_div_of_nonneg_right hx (norm_nonneg x)
  have aux {g : Position → ℝ} (h : Integrable g) (hn : ∀ x, 0 ≤ g x)
      (hi : Integrable (fun x => g x / ‖x‖)) :
      Integrable (fun x => 1/‖x‖) (fromDensity g) := by
    rw [fromDensity_int h hn]
    simpa only [mul_one_div] using hi
  obtain ⟨hi,he⟩ := shell_cross (μ := fromDensity ρ) (withDensity_absolutelyContinuous _ _) (aux hr hp har)
  obtain ⟨hj,hf⟩ := shell_cross (μ := fromDensity σ) (withDensity_absolutelyContinuous _ _) (aux hs hq ha)
  let k (p : Position × Position) := 1 / max ‖p.1‖ ‖p.2‖
  rw [← he,← hf,(fromDensity_pair hr hp k).2,(fromDensity_pair hs hq k).2]
  refine integral_mono_ae ((fromDensity_pair hr hp k).1.mp hi)
    ((fromDensity_pair hs hq k).1.mp hj) ?_
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hle,
    Measure.quasiMeasurePreserving_snd.ae hle] with p hx hy
  exact mul_le_mul_of_nonneg_right (mul_le_mul hx hy (hp _) (hq _)) (by unfold k; positivity)

theorem radial_hartree (Z N : ℕ) {κ : ℕ → Type} [∀ k, Fintype (κ k)]
    (u : ∀ k, Fin 2 → κ k → Orbital) (hu : ∀ k s i, Regular (u k s i))
    (hp : ∀ k s, Contractive (u k s))
    {ρ : Position → ℝ} (hr : Integrable ρ) (hq : ∀ x, 0 ≤ ρ x)
    (ha : Integrable (fun x => ρ x / ‖x‖)) (hn : (∫ x, ρ x) ≤ N)
    (hle : ∀ k, frameDensity (u k) ≤ᵐ[volume] ρ)
    (hd : ∀ᵐ x, Tendsto (fun k => frameDensity (u k) x) atTop (𝓝 (ρ x)))
    {T : ℝ} (ht : Tendsto (fun k => frameT (u k)) atTop (𝓝 T)) :
    E Z N ≤ T + radialV Z (fromDensity ρ) := by
  have hA : Tendsto (fun k => ∫ x, frameDensity (u k) x / ‖x‖) atTop
      (𝓝 (∫ x, ρ x / ‖x‖)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ρ x / ‖x‖)
      (fun k => by
        simp only [div_eq_mul_inv]
        exact (frame_integrable (hu k)).aestronglyMeasurable.mul
          (show Measurable (fun x : Space => ‖x‖⁻¹) by fun_prop).aestronglyMeasurable)
      ha (fun k => ?_) ?_
    · filter_upwards [hle k] with x hx
      rw [Real.norm_of_nonneg (div_nonneg (frame_nonneg _ _) (norm_nonneg _))]
      exact div_le_div_of_nonneg_right hx (norm_nonneg x)
    filter_upwards [hd] with x hx using hx.div_const _
  rw [radialV,attraction,fromDensity_integral hr hq]
  simp only [mul_one_div]
  refine ge_of_tendsto' (ht.add ((tendsto_const_nhds).sub (hA.const_mul (Z:ℝ)))) ?_
  intro k
  have h := frame_integrable (hu k)
  have hm := (integral_mono_ae h hr (hle k)).trans hn
  have he := radial_finite_hartree Z N _ (hu k) (hp k) hm
  rw [radialV,attraction,fromDensity_integral h (frame_nonneg _)] at he
  simp only [mul_one_div] at he
  have hdir := radial_direct_mono h hr (frame_nonneg _) hq (hle k) ha
  exact he.trans (by linarith only [hdir])



theorem complement_contractive {u : ι → Orbital} (hu : ∀ i, Regular (u i))
    (hp : Contractive u) {v : Fin M → Orbital} (hv : ∀ j, Regular (v j))
    (ho : Slater.Orthonormal v (fun _ => 0))
    (hx : ∀ i j, overlap (u i).f (v j).f = 0)
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    Contractive (Sum.elim u (fun j => scaleOrb (Real.sqrt a) (v j))) := by
  intro f hf
  let c := fun j => overlap f (v j).f
  let g := (combine v c).f
  have hg : MemLp g 2 := (combine_regular hv c).mem
  have he (i) : overlap (u i).f g = 0 := by
    unfold g
    rw [overlap_combine hv (hu i).mem]
    simp [hx]
  have hg' (j) : overlap g (v j).f = c j := by
    rw [overlap_comm]
    unfold g
    rw [overlap_combine hv (hv j).mem]
    simp only [overlap,ho _ _ rfl,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
  have hgf : overlap f g = ∑ j, c j ^ 2 := by
    unfold g
    rw [overlap_combine hv hf]
    exact Finset.sum_congr rfl fun _ _ => (sq _).symm
  have hgg : overlap g g = ∑ j, c j ^ 2 := by
    rw [overlap_combine hv hg c]
    simp only [hg',sq]
  have hr {p : Space → ℝ} (h : MemLp p 2) :
      overlap (f-g) p = overlap f p - overlap g p := by
    unfold overlap
    simp only [Pi.sub_apply,sub_mul]
    exact integral_sub (hf.integrable_mul h) (hg.integrable_mul h)
  have hmass : mass (f-g) = mass f - ∑ j, c j ^ 2 := by
    have heq (q) : mass q = overlap q q := by simp only [mass,overlap,sq]
    rw [heq,hr (hf.sub hg),overlap_comm f _,overlap_comm g _,hr hf,hr hg,overlap_comm g f,
      hgf,hgg,heq]
    ring
  have ht := hp _ (hf.sub hg)
  have eq i : overlap (f-g) (u i).f = overlap f (u i).f := by
    rw [hr (hu i).mem,overlap_comm g _,he,sub_zero]
  simp only [eq,hmass] at ht
  rw [Fintype.sum_sum_type]
  refine (add_le_add ht (Finset.sum_le_sum fun j _ => ?_)).trans
    (sub_add_cancel (mass f) (∑ j, c j ^ 2)).le
  have hs : overlap f (scaleOrb (Real.sqrt a) (v j)).f = Real.sqrt a * c j := by
    simp only [overlap,scaleOrb,mul_left_comm (f _),integral_const_mul,c]
  change overlap f (scaleOrb (Real.sqrt a) (v j)).f ^ 2 ≤ _
  rw [hs,mul_pow,Real.sq_sqrt ha.1]
  exact mul_le_of_le_one_left (sq_nonneg _) ha.2

def extraFrame (u : Fin 2 → ι → Orbital) (v : Fin M → Orbital) (a : ℝ) (s : Fin 2) :=
  Sum.elim (u s) (fun j => scaleOrb (Real.sqrt (if s = 0 then a else 0)) (v j))

theorem extraFrame_valid {u : Fin 2 → ι → Orbital} (hu : ∀ s i, Regular (u s i))
    (hp : ∀ s, Contractive (u s)) {v : Fin M → Orbital} (hv : ∀ j, Regular (v j))
    (ho : Slater.Orthonormal v (fun _ => 0))
    (hx : ∀ s i j, overlap (u s i).f (v j).f = 0)
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (∀ s i, Regular (extraFrame u v a s i)) ∧ (∀ s, Contractive (extraFrame u v a s)) := by
  refine ⟨fun s i => ?_,fun s => complement_contractive (hu s) (hp s) hv ho (hx s) ?_⟩
  · cases i with
    | inl i => exact hu s i
    | inr j => exact (hv j).scale _
  split
  · exact ha
  exact ⟨le_rfl,zero_le_one⟩

theorem extraFrame_density (u : Fin 2 → ι → Orbital) (v : Fin M → Orbital)
    {a : ℝ} (ha : 0 ≤ a) (x) :
    frameDensity (extraFrame u v a) x = frameDensity u x + a * ∑ j, (v j).f x ^ 2 := by
  simp [frameDensity,extraFrame,Fintype.sum_sum_type,Fin.sum_univ_two,scaleOrb,mul_pow,
    Real.sq_sqrt ha,Finset.mul_sum]
  ring


open Occupation
variable {m : ℕ}

theorem graphDensity_nonneg (F : fermionGraph (m+1)) (x : Space) :
    0 ≤ graphDensity F x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _

theorem graphDensity_integrable (F : fermionGraph (m+1)) : Integrable (graphDensity F) := by
  have h i := (rows_mem (graphFormVector_sobolev F).1 i).norm.integrable_sq.integral_prod_left
  exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun i _ =>
    Measure.ae_count_iff.mp (h i).prod_right_ae s

theorem graphDensity_integral (F : fermionGraph (m+1)) {w : Space → ℝ}
    (hw : Measurable w) {C : ℝ} (hb : ∀ x, ‖w x‖ ≤ C) :
    (∫ x, graphDensity F x * w x) = ∫ x, w x ∂marginal F := by
  let f := (graphFormVector F).value
  have hv := (graphFormVector_sobolev F).1
  have h (i : Fin (m+1)) :
      Integrable (fun z => w (z i).2 * ‖joint f z‖^2) (sitesMeasure (m+1)) :=
    (joint_memLp hv).norm.integrable_sq.bdd_mul
      ((hw.comp (measurable_snd.comp (measurable_pi_apply i))).aestronglyMeasurable)
      (ae_of_all _ fun z => hb (z i).2)
  have hi (i : Fin (m+1)) :
      Integrable (fun z => w z.1.2 * ‖rows i f z‖^2) (siteMeasure.prod (sitesMeasure m)) :=
    (rows_mem hv i).norm.integrable_sq.bdd_mul
      (hw.comp (measurable_snd.comp measurable_fst)).aestronglyMeasurable
      (ae_of_all _ fun z => hb z.1.2)
  have he (i : Fin (m+1)) :
      (∫ z, w z.1.2 * ‖rows i f z‖^2 ∂siteMeasure.prod (sitesMeasure m)) =
        ∑ s, ∫ x, w (x i) * ‖f s x‖^2 := by
    refine Eq.trans ?_ (((splitParticle_mp i).symm.integral_comp'
      (fun z => w (z i).2 * ‖joint f z‖^2)).trans (site_integral (h i)))
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [rows,splitParticle,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply]
  have hr (i) : Integrable (fun z : Site => w z.2 * rowDensity i f z.1 z.2) siteMeasure := by
    have ht := (hi i).integral_prod_left
    simpa only [integral_const_mul,rowDensity] using ht
  have hs i s : Integrable (fun x => w x * rowDensity i f s x) :=
    Measure.ae_count_iff.mp (hr i).prod_right_ae s
  have hm s i : Integrable (fun x => w (x i) * ‖graphComponent s none F x‖^2) :=
    (Lp.memLp (graphComponent s none F)).norm.integrable_sq.bdd_mul
      (hw.comp (measurable_pi_apply i)).aestronglyMeasurable (ae_of_all _ fun x => hb (x i))
  rw [(marginal_integral F hw hm).2]
  have eq i : (∑ s, ∫ x, w x * rowDensity i f s x) = ∑ s, ∫ x, w (x i) * ‖f s x‖^2 := by
    rw [← he i,integral_prod _ (hi i)]
    simp only [integral_const_mul]
    exact (show (∫ z, w z.2 * rowDensity i f z.1 z.2 ∂siteMeasure) =
      ∑ s, ∫ x, w x * rowDensity i f s x by rw [integral_prod _ (hr i),integral_count]).symm
  have hs' s := integrable_finsetSum Finset.univ fun i _ => hs i s
  simp only [graphDensity,mul_comm _ (w _),Finset.mul_sum]
  rw [integral_finsetSum _ (fun s _ => hs' s)]
  simp_rw [integral_finsetSum _ (fun i _ => hs i _)]
  rw [Finset.sum_comm]
  simp_rw [eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [f,graphFormVector_value_eq,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hm s i)]

theorem graphDensity_marginal (F : fermionGraph (m+1)) :
    fromDensity (graphDensity F) = marginal F := by
  have hi := graphDensity_integrable F
  have hn := graphDensity_nonneg F
  have := fromDensity_finite hi hn
  ext S hS
  let f := S.indicator (fun _ => (1:ℝ))
  have he := (fromDensity_integral hi hn f).trans
    (graphDensity_integral F (measurable_const.indicator hS) (C := 1)
      (fun x => by by_cases hx : x ∈ S <;> simp [f,hx]))
  have eq (μ : Measure Position) : (∫ x, f x ∂μ) = (μ S).toReal := by
    unfold f
    rw [integral_indicator hS]
    simp [measureReal_def]
  rw [eq,eq] at he
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp he

theorem graph_radial_hartree (Z : ℕ) (F : fermionGraph (m+1))
    (hm : formMass (graphFormVector F) = 1) {p : Space → ℝ} {L : NNReal}
    (hp : LipschitzWith L p) (hb : ∀ x, p x ∈ Set.Icc (0:ℝ) 1) :
    let ρ := fun x => p x ^ 2 * graphDensity F x
    E Z (m+1) ≤ localKinetic F p + radialV Z (fromDensity ρ) := by
  let ρ := fun x => p x ^ 2 * graphDensity F x
  have hn := graphDensity_nonneg F
  have hi := graphDensity_integrable F
  have hpos x : 0 ≤ ρ x := mul_nonneg (sq_nonneg _) (hn x)
  have hle x : ρ x ≤ graphDensity F x :=
    mul_le_of_le_one_left (hn x) (pow_le_one₀ (hb x).1 (hb x).2)
  have hr : Integrable ρ := hi.mono_nonneg
    ((hp.continuous.measurable.pow_const 2).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (ae_of_all _ hpos) (ae_of_all _ hle)
  have ha := (marginal_attraction F).1
  rw [← graphDensity_marginal F,fromDensity_int hi hn] at ha
  simp only [mul_one_div] at ha
  have ht : Integrable (fun x => ρ x / ‖x‖) := ha.mono_nonneg
    (by simp only [div_eq_mul_inv]; exact hr.aestronglyMeasurable.mul (show Measurable (fun x : Space => ‖x‖⁻¹) by fun_prop).aestronglyMeasurable)
    (ae_of_all _ fun x => div_nonneg (hpos x) (norm_nonneg _))
    (ae_of_all _ fun x => div_le_div_of_nonneg_right (hle x) (norm_nonneg _))
  have hmass : (∫ x, ρ x) ≤ ((m+1 : ℕ) : ℝ) := by
    have h := graphDensity_integral F (w := fun _ => 1) measurable_const
      (C := 1) (fun _ => by simp)
    simp only [mul_one,integral_const,smul_eq_mul,marginal_mass,hm] at h
    exact (integral_mono hr hi hle).trans_eq h
  obtain ⟨w,B,hB⟩ := exists_hilbertBasis ℂ (TailL2 m)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : MeasureTheory.IsSeparable (sitesMeasure m) := isSeparable_of_sigmaFinite (sitesMeasure m)
  have : SecondCountableTopology (TailL2 m) := Lp.SecondCountableTopology
  have : Countable w := OAI.Coulomb.orthonormal_subtype_countable (hB ▸ B.orthonormal)
  obtain ⟨S,_,hS⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset w)
  exact radial_hartree Z (m+1) (fun k => graphTrial F B p (S k))
    (fun k => graphTrial_reg F B hp hb (S k)) (fun k => graphTrial_contractive F hm B hp hb (S k))
    hr hpos ht hmass (fun k => graphTrial_density_le F B p (S k))
    ((graphTrial_density_limit F B p).mono fun _ h => h.comp hS)
    ((graphTrial_kinetic F B hp hb).comp hS)


theorem extraFrame_energy {u : Fin 2 → ι → Orbital} (hu : ∀ s i, Regular (u s i))
    {v : Fin M → Orbital} (hv : ∀ j, Regular (v j)) {a : ℝ} (ha : 0 ≤ a) :
    frameT (extraFrame u v a) = frameT u + a * ((∑ j, Slater.kinetic (v j))/2) := by
  have h (s i) : Regular (extraFrame u v a s i) := by
    cases i with
    | inl i => exact hu s i
    | inr j => exact (hv j).scale _
  have hs (b : ℝ) (hb : 0 ≤ b) (w : Orbital) :
      Slater.kinetic (scaleOrb (Real.sqrt b) w) = b * Slater.kinetic w := by
    simp only [Slater.kinetic,scaleOrb,mul_pow,Real.sq_sqrt hb,integral_const_mul,Finset.mul_sum]
  rw [frameT_eq h,frameT_eq hu]
  simp only [extraFrame,Fin.sum_univ_two,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false,hs a ha,hs 0 le_rfl,zero_mul,
    Finset.sum_const_zero,← Finset.mul_sum]
  ring

def extraDensity (ρ : Position → ℝ) (v : Fin M → Orbital) (a : ℝ) (x : Position) :=
  ρ x + a * ∑ j, (v j).f x ^ 2

theorem radial_hartree_extra (Z N : ℕ) {κ : ℕ → Type} [∀ k, Fintype (κ k)]
    (u : ∀ k, Fin 2 → κ k → Orbital) (hu : ∀ k s i, Regular (u k s i))
    (hp : ∀ k s, Contractive (u k s))
    {ρ : Position → ℝ} (hr : Integrable ρ) (hq : ∀ x, 0 ≤ ρ x)
    (ha : Integrable (fun x => ρ x / ‖x‖))
    (hle : ∀ k, frameDensity (u k) ≤ᵐ[volume] ρ)
    (hd : ∀ᵐ x, Tendsto (fun k => frameDensity (u k) x) atTop (𝓝 (ρ x)))
    {T : ℝ} (ht : Tendsto (fun k => frameT (u k)) atTop (𝓝 T))
    {v : Fin M → Orbital} (hv : ∀ j, Regular (v j)) (ho : Slater.Orthonormal v (fun _ => 0))
    (hx : ∀ k s i j, overlap (u k s i).f (v j).f = 0)
    {a : ℝ} (hw : a ∈ Set.Icc (0:ℝ) 1) (hn : (∫ x, ρ x) + a*M ≤ N) :
    E Z N ≤ (T + a * ((∑ j, Slater.kinetic (v j))/2)) + radialV Z (fromDensity (extraDensity ρ v a)) := by
  have he k := extraFrame_valid (hu k) (hp k) hv ho (hx k) hw
  have hi := integrable_finsetSum Finset.univ fun j _ => (hv j).mem.integrable_sq
  have hmass (j) : (∫ x, (v j).f x ^ 2) = 1 := by simpa only [sq,ite_true] using ho j j rfl
  refine radial_hartree Z N (ρ := extraDensity ρ v a) (fun k => extraFrame (u k) v a)
    (fun k => (he k).1) (fun k => (he k).2) (hr.add (hi.const_mul a))
    (fun x => add_nonneg (hq x) (mul_nonneg hw.1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    ?_ ?_ ?_ ?_ ?_
  · simp only [extraDensity,add_div,mul_div_assoc,Finset.sum_div]
    exact ha.add ((integrable_finsetSum _ (fun j _ => (hv j).attraction)).const_mul a)
  · unfold extraDensity
    rw [integral_add hr (hi.const_mul a),integral_const_mul,
      integral_finsetSum _ (fun j _ => (hv j).mem.integrable_sq)]
    simpa only [hmass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using hn
  · intro k
    filter_upwards [hle k] with x hh
    rw [extraFrame_density _ _ hw.1]
    exact add_le_add_left hh _
  · filter_upwards [hd] with x hh
    simp only [extraFrame_density _ _ hw.1,extraDensity]
    exact hh.add_const _
  simp only [extraFrame_energy (hu _) hv hw.1]
  exact ht.add_const _

theorem localized_radial_hartree_extra (Z : ℕ) (F : fermionGraph (m+1))
    (hm : formMass (graphFormVector F) = 1) {p : Position → ℝ} {L : NNReal}
    (hp : LipschitzWith L p) (hb : ∀ x, p x ∈ Set.Icc (0:ℝ) 1)
    {v : Fin M → Orbital} (hv : ∀ j, Regular (v j)) (ho : Slater.Orthonormal v (fun _ => 0))
    (hx : ∀ j x, (v j).f x ≠ 0 → p x = 0)
    {a : ℝ} (hw : a ∈ Set.Icc (0:ℝ) 1)
    (hn : (∫ x, p x ^ 2 * graphDensity F x) + a*M ≤ ((m+1:ℕ):ℝ)) :
    let ρ := fun x => p x ^ 2 * graphDensity F x
    E Z (m+1) ≤ (localKinetic F p + a * ((∑ j, Slater.kinetic (v j))/2)) +
      radialV Z (fromDensity (extraDensity ρ v a)) := by
  let ρ := fun x => p x ^ 2 * graphDensity F x
  have hi := graphDensity_integrable F
  have hpos := graphDensity_nonneg F
  have hρ x : 0 ≤ ρ x := mul_nonneg (sq_nonneg _) (hpos x)
  have hle x : ρ x ≤ graphDensity F x :=
    mul_le_of_le_one_left (hpos x) (pow_le_one₀ (hb x).1 (hb x).2)
  have hr : Integrable ρ := hi.mono_nonneg
    ((hp.continuous.measurable.pow_const 2).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (ae_of_all _ hρ) (ae_of_all _ hle)
  have ha := (marginal_attraction F).1
  rw [← graphDensity_marginal F,fromDensity_int hi hpos] at ha
  simp only [mul_one_div] at ha
  have ht : Integrable (fun x => ρ x / ‖x‖) := ha.mono_nonneg
    (by simp only [div_eq_mul_inv]
        exact hr.aestronglyMeasurable.mul (show Measurable (fun x : Space => ‖x‖⁻¹)
          by fun_prop).aestronglyMeasurable)
    (ae_of_all _ fun x => div_nonneg (hρ x) (norm_nonneg _))
    (ae_of_all _ fun x => div_le_div_of_nonneg_right (hle x) (norm_nonneg _))
  obtain ⟨w,B,hB⟩ := exists_hilbertBasis ℂ (TailL2 m)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : MeasureTheory.IsSeparable (sitesMeasure m) := isSeparable_of_sigmaFinite (sitesMeasure m)
  have : SecondCountableTopology (TailL2 m) := Lp.SecondCountableTopology
  have : Countable w := OAI.Coulomb.orthonormal_subtype_countable (hB ▸ B.orthonormal)
  obtain ⟨S,_,hS⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset w)
  refine radial_hartree_extra Z (m+1) (fun k => graphTrial F B p (S k))
    (fun k => graphTrial_reg F B hp hb (S k)) (fun k => graphTrial_contractive F hm B hp hb (S k))
    hr hρ ht (fun k => graphTrial_density_le F B p (S k))
    ((graphTrial_density_limit F B p).mono fun _ h => h.comp hS)
    ((graphTrial_kinetic F B hp hb).comp hS) hv ho ?_ hw hn
  intro k s i j
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun x => ?_
  by_cases hz : (v j).f x = 0
  · simp [hz]
  simp [graphTrial,graphOrb,localize,hx j x hz]


theorem ground_radial_hartree (Z : ℕ) (F : fermionGraph (m+1))
    (hm : formMass (graphFormVector F) = 1) :
    E Z (m+1) ≤ formKinetic (graphFormVector F) + radialV Z (marginal F) := by
  have h := graph_radial_hartree Z F hm (LipschitzWith.const (1:ℝ))
    (fun _ => ⟨zero_le_one,le_rfl⟩)
  simpa only [one_pow,one_mul,localKinetic_one,graphDensity_marginal] using h

end
end AtomicIonization.Unconditional.Screening
