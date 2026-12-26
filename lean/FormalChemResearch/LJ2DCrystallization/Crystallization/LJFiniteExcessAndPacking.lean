module

public import Batteries.Tactic.OpenPrivate
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJStage4Defs
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJPeriodicUniquenessBridge
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36Operators
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJEwaldConstants
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36PoissonDeriv
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJ2DAnalyticBridgeAndUniqueness
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBochnerKernel

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LJBochnerKernel LJ2DAnalyticBridgeAndUniqueness
open LJMod36PoissonDeriv (aStar ℓ)
open LJMod36Operators (Blocks Solves f_LJ fhat_LJ)
open LJEwaldConstants (CposVal CnegVal)
open LJMod36Spectral (Node)
open MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace LJStage4

attribute [local irreducible] f_LJ fhat_LJ Solves
/-- The strict interpolation certificate used for the finite-configuration estimates. -/
structure StrictCertificate where
  z : Blocks
  hSolves : Solves CposVal CnegVal z
  hInt : Integrable (fhat_LJ CposVal CnegVal z)
  hNonneg : ∀ ξ : Point2, 0 ≤ fhat_LJ CposVal CnegVal z ξ
  hInv : ∀ u : Point2, f_LJ CposVal CnegVal z u =
    ∫ ξ : Point2, fhat_LJ CposVal CnegVal z ξ * Real.cos (2 * Real.pi * inner ℝ u ξ)
  hMinorant : ∀ x : Point2, x ≠ 0 →
    f_LJ CposVal CnegVal z (ℓ⁻¹ • x) ≤ ljPotential ‖x‖
  hStrict : ∀ x : Point2, x ≠ 0 → (∀ n : Node, ‖x‖ ^ 2 ≠ (n.val : ℝ) * aStar ^ 2) →
    f_LJ CposVal CnegVal z (ℓ⁻¹ • x) < ljPotential ‖x‖
  hZeroGap : -(1 / 2 : ℝ) * f_LJ CposVal CnegVal z 0 = e_tri Z_A2_6 Z_A2_12

theorem scale_lb : 98 / 100 ≤ aStar := LJEwaldConstants.a_star_ge_98_100

theorem star_pos : 0 < aStar := by linarith [scale_lb]

theorem rescaling_pos : 0 < ℓ :=
  mul_pos (Real.sqrt_pos.mpr LJA2ThetaPoisson.bGeom_pos) star_pos

namespace StrictCertificate

variable (cert : StrictCertificate)

theorem cosine_bound (u ξ : Point2) :
    ‖fhat_LJ CposVal CnegVal cert.z ξ * Real.cos (2 * Real.pi * inner ℝ u ξ)‖ ≤
      fhat_LJ CposVal CnegVal cert.z ξ := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cert.hNonneg ξ)]
  exact mul_le_of_le_one_right (cert.hNonneg ξ) (Real.abs_cos_le_one _)

theorem continuous_f_LJ : Continuous (f_LJ CposVal CnegVal cert.z) := by
  rw [funext cert.hInv]
  refine continuous_of_dominated (fun u => ?_) (fun u => Eventually.of_forall (cert.cosine_bound u))
    cert.hInt (Eventually.of_forall fun ξ => ?_)
  · exact cert.hInt.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · fun_prop

theorem abs_f_LJ_le (u : Point2) :
    |f_LJ CposVal CnegVal cert.z u| ≤ f_LJ CposVal CnegVal cert.z 0 := by
  rw [cert.hInv u, cert.hInv 0, ← Real.norm_eq_abs]
  simp only [inner_zero_left, mul_zero, Real.cos_zero, mul_one]
  exact norm_integral_le_of_norm_le cert.hInt (Eventually.of_forall (cert.cosine_bound u))

theorem radial_f_LJ {x y : Point2} (h : ‖x‖ = ‖y‖) :
    f_LJ CposVal CnegVal cert.z x = f_LJ CposVal CnegVal cert.z y := by
  unfold f_LJ
  rw [LJMod36Operators.rawPair_radial _ _ _ _ x y h]
  simp only [V_long, h]

def ray (r : ℝ) : Point2 := r • (EuclideanSpace.single 0 1 : Point2)

theorem norm_ray {r : ℝ} (hr : 0 ≤ r) : ‖ray r‖ = r := by
  simp [ray, norm_smul, abs_of_nonneg hr]

def radialExcess (r : ℝ) : ℝ :=
  ljPotential r - f_LJ CposVal CnegVal cert.z (ℓ⁻¹ • ray r)

theorem radialExcess_norm (x : Point2) : cert.radialExcess ‖x‖ =
    ljPotential ‖x‖ - f_LJ CposVal CnegVal cert.z (ℓ⁻¹ • x) := by
  unfold radialExcess
  refine congrArg (ljPotential ‖x‖ - ·) ?_
  exact cert.radial_f_LJ (by rw [norm_smul, norm_smul, norm_ray (norm_nonneg _)])

theorem radialExcess_continuousAt {r : ℝ} (hr : 0 < r) : ContinuousAt cert.radialExcess r := by
  have hv : ContinuousAt ljPotential r := by
    have hne := hr.ne'
    unfold ljPotential
    fun_prop
  have hx : Continuous (fun t : ℝ => ℓ⁻¹ • ray t) := by unfold ray; fun_prop
  exact hv.sub (cert.continuous_f_LJ.comp hx).continuousAt

theorem radialExcess_at_zero : Tendsto cert.radialExcess (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun r : ℝ => r⁻¹ ^ 6) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp tendsto_inv_nhdsGT_zero
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 3),
    ht.eventually (eventually_ge_atTop (M + f_LJ CposVal CnegVal cert.z 0))] with r hr hM
  have hf := (le_abs_self _).trans (cert.abs_f_LJ_le (ℓ⁻¹ • ray r))
  unfold radialExcess ljPotential
  nlinarith

theorem radialExcess_pos {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hs : ∀ m : Node, δ ≤ |r - aStar * Real.sqrt (m.val : ℝ)|) :
    0 < cert.radialExcess r := by
  have hnorm := norm_ray hr.le
  have hn : ray r ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact hr)
  have h := cert.hStrict (ray r) hn
  rw [hnorm] at h
  unfold radialExcess
  rw [sub_pos]
  refine h fun m he => ?_
  have hm : 0 ≤ (m.val : ℝ) := by exact_mod_cast m.property.1.le
  have heq : r = aStar * Real.sqrt (m.val : ℝ) := by
    have ha := star_pos
    apply (sq_eq_sq₀ hr.le (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hm, mul_comm, he]
  exact (sub_ne_zero.mp (abs_pos.mp (hδ.trans_le (hs m)))) heq

end StrictCertificate

theorem exists_off_shell_excess_floor (cert : StrictCertificate) {R₀ δ : ℝ}
    (hR₀ : 0 < R₀) (hδ : 0 < δ) :
    ∃ c > 0, ∀ x : Point2, x ≠ 0 → ‖x‖ ≤ R₀ →
      (∀ m : Node, δ ≤ |‖x‖ - aStar * Real.sqrt (m.val : ℝ)|) →
      c ≤ ljPotential ‖x‖ - f_LJ CposVal CnegVal cert.z (ℓ⁻¹ • x) := by
  obtain ⟨t, ht, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (cert.radialExcess_at_zero.eventually (eventually_ge_atTop 1))
  let a := min t (R₀ / 2)
  have ha : 0 < a := lt_min ht (half_pos hR₀)
  let K := Set.Icc a R₀ ∩ {r : ℝ | ∀ m : Node, δ ≤ |r - aStar * Real.sqrt (m.val : ℝ)|}
  have hK : IsCompact K := by
    apply isCompact_Icc.inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun m => isClosed_le continuous_const (by fun_prop)
  have hp (r : ℝ) (hr : r ∈ K) : 0 < r := ha.trans_le hr.1.1
  have hfloor : ∃ c > 0, c ≤ 1 ∧ ∀ r ∈ K, c ≤ cert.radialExcess r := by
    by_cases hn : K.Nonempty
    · obtain ⟨s, hs, hmin⟩ := hK.exists_isMinOn hn
        (show ContinuousOn cert.radialExcess K from
          fun r hr => (cert.radialExcess_continuousAt (hp r hr)).continuousWithinAt)
      exact ⟨min 1 (cert.radialExcess s), lt_min one_pos (cert.radialExcess_pos (hp s hs) hδ hs.2),
        min_le_left _ _, fun _ hr => (min_le_right _ _).trans (hmin hr)⟩
    · exact ⟨1, one_pos, le_rfl, fun r hr => (hn ⟨r, hr⟩).elim⟩
  obtain ⟨c, hc, hc1, hmin⟩ := hfloor
  refine ⟨c, hc, fun x hx hxR hs => ?_⟩
  rw [← cert.radialExcess_norm]
  rcases lt_or_ge ‖x‖ a with h | h
  · exact hc1.trans (hsmall ⟨norm_pos_iff.mpr hx, h.trans_le (min_le_left _ _)⟩)
  · exact hmin _ ⟨⟨h, hxR⟩, hs⟩

/-- The endpoints are ordered, matching the double sum in the rescaled Bochner bound. -/
def badPairs {N : ℕ} (X : Fin N → Point2) (R₀ δ : ℝ) :=
  (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => IsBadPair X R₀ δ p.1 p.2)

theorem pair_excess_concentration_of_cert (cert : StrictCertificate) {R₀ δ : ℝ}
    (hR₀ : 0 < R₀) (hδ : 0 < δ) :
    ∃ c > 0, ∀ {N : ℕ} (X : Fin N → Point2), Function.Injective X → 1 ≤ N →
      (((Finset.univ : Finset (Fin N × Fin N)).filter
        (fun p => IsBadPair X R₀ δ p.1 p.2)).card : ℝ) ≤
          (2 * (N : ℝ) / c) * (ljEnergy X / (N : ℝ) - e_tri Z_A2_6 Z_A2_12) := by
  obtain ⟨c, hc, hfloor⟩ := exists_off_shell_excess_floor cert hR₀ hδ
  refine ⟨c, hc, ?_⟩
  intro N X hInj hN
  have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcf : CollisionFree X := fun _ _ h => hInj.ne h
  let E (i j : Fin N) := ljPotential ‖X i - X j‖ - f_LJ CposVal CnegVal cert.z (ℓ⁻¹ • (X i - X j))
  have hcount : ((badPairs X R₀ δ).card : ℝ) * c ≤ ∑ i, ∑ j with j ≠ i, E i j := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, badPairs, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hb : IsBadPair X R₀ δ i j
    · rw [ite_eq_left hb, ite_eq_left hb.1.symm]
      exact hfloor _ (sub_ne_zero.mpr (hcf i j hb.1)) hb.2.1 hb.2.2
    · rw [ite_eq_right hb]
      split
      · next h => exact sub_nonneg.mpr (cert.hMinorant _ (sub_ne_zero.mpr (hcf i j h.symm)))
      · exact le_rfl
  have hbound := LJPeriodicUniquenessBridge.bochner_lj_rescaled_excess_ge hN X hcf ℓ rescaling_pos
    (f_LJ CposVal CnegVal cert.z) _ cert.hInt cert.hNonneg cert.hInv
  rw [cert.hZeroGap] at hbound
  have h := (mul_le_mul_of_nonneg_left hcount (show 0 ≤ 1 / (2 * (N : ℝ)) by positivity)).trans hbound
  calc
    _ = 2 * (N : ℝ) / c * (1 / (2 * (N : ℝ)) * (((badPairs X R₀ δ).card : ℝ) * c)) := by
      change ((badPairs X R₀ δ).card : ℝ) = _
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem pair_excess_tendsto_zero_of_cert (cert : StrictCertificate)
    (X : ∀ N : ℕ, Fin N → Point2) (hInj : ∀ N, Function.Injective (X N))
    (hLim : Tendsto (fun N => ljEnergy (X N) / (N : ℝ)) atTop (𝓝 (e_tri Z_A2_6 Z_A2_12)))
    {R₀ δ : ℝ} (hR₀ : 0 < R₀) (hδ : 0 < δ) :
    Tendsto (fun N => (((Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p => IsBadPair (X N) R₀ δ p.1 p.2)).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  obtain ⟨c, hc, hcount⟩ := pair_excess_concentration_of_cert cert hR₀ hδ
  have hu := (hLim.sub_const (e_tri Z_A2_6 Z_A2_12)).const_mul (2 / c)
  rw [sub_self, mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun N => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ hpos]
  exact (hcount (X N) (hInj N) hN).trans_eq (by ring)

/-! Area packing and the dyadic tail estimate for a general finite indexed family. -/



theorem disk_packing_card {ι : Type*} (s : Finset ι) (Y : ι → Point2) (x : Point2)
    {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b ≤ ‖Y i - Y j‖)
    (hmax : ∀ i ∈ s, ‖Y i - x‖ ≤ r) :
    (s.card : ℝ) ≤ (2 * r / b + 1) ^ 2 := by
  let U := ⋃ i ∈ s, Metric.ball (Y i) (b / 2)
  have hd : (s : Set ι).PairwiseDisjoint (fun i => Metric.ball (Y i) (b / 2)) := by
    intro i hi j hj hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm, add_halves]
    exact hsep i hi j hj hij
  have harea : volume.real U = s.card * ((b / 2)^2 * Real.pi) := by
    rw [show volume.real U = _ from measureReal_biUnion_finset hd
      (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_ne_top)]
    simp only [disk_area _ (half_pos hb).le, Finset.sum_const, nsmul_eq_mul]
  have hsub : U ⊆ Metric.ball x (r + b / 2) := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hy
    apply Metric.mem_ball.mpr
    apply (dist_triangle y (Y i) x).trans_lt
    rw [dist_eq_norm (Y i) x, add_comm r]
    exact add_lt_add_of_lt_of_le (Metric.mem_ball.mp hyi) (hmax i hi)
  have h := measureReal_mono (μ := volume) hsub
  rw [harea, disk_area _ (by positivity : 0 ≤ r + b / 2)] at h
  apply le_of_mul_le_mul_right _ (show 0 < (b / 2)^2 * Real.pi by positivity)
  exact h.trans_eq (by field_simp)

/-- Each annulus costs at most (36 / b²) ρ⁻⁴. Doubling ρ gives ratio 1/16. -/
def C_dyad (b : ℝ) : ℝ := (36 / b ^ 2) * (16 / 15)

theorem C_dyad_pos {b : ℝ} (hb : 0 < b) : 0 < C_dyad b := by
  unfold C_dyad
  positivity

theorem annulus_inverse_sixth {ι : Type*} (s : Finset ι) (Y : ι → Point2) (x : Point2)
    {b ρ : ℝ} (hb : 0 < b) (hρ : b / 2 ≤ ρ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b ≤ ‖Y i - Y j‖)
    (hmin : ∀ i ∈ s, ρ ≤ ‖Y i - x‖) (hmax : ∀ i ∈ s, ‖Y i - x‖ < 2 * ρ) :
    ∑ i ∈ s, ‖Y i - x‖⁻¹ ^ 6 ≤ 36 / b ^ 2 * ρ⁻¹ ^ 4 := by
  have hp := (half_pos hb).trans_le hρ
  have hc := disk_packing_card s Y x hb (by positivity : 0 ≤ 2 * ρ) hsep
    (fun i hi => (hmax i hi).le)
  have hfactor : 2 * (2 * ρ) / b + 1 ≤ 6 * ρ / b := by
    field_simp
    linarith
  calc
    _ ≤ s.card • (ρ⁻¹ ^ 6) := Finset.sum_le_card_nsmul _ _ _ (fun i hi =>
      pow_le_pow_left₀ (by positivity) (inv_anti₀ hp (hmin i hi)) _)
    _ ≤ (6 * ρ / b)^2 * ρ⁻¹ ^ 6 := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (hc.trans (pow_le_pow_left₀ (by positivity) hfactor _)) (by positivity)
    _ = _ := by field_simp; ring

/-- Induct on the number of remaining annuli, absorbing the geometric sum exactly. -/
theorem dyadic_truncation {ι : Type*} (Y : ι → Point2) (x : Point2)
    {b : ℝ} (hb : 0 < b) (k : ℕ) (s : Finset ι) {ρ : ℝ} (hρ : b / 2 ≤ ρ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b ≤ ‖Y i - Y j‖)
    (hmin : ∀ i ∈ s, ρ ≤ ‖Y i - x‖) (hmax : ∀ i ∈ s, ‖Y i - x‖ < 2 ^ k * ρ) :
    ∑ i ∈ s, ‖Y i - x‖⁻¹ ^ 6 ≤ C_dyad b * ρ⁻¹ ^ 4 := by
  induction k generalizing s ρ with
  | zero =>
    have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      (not_lt_of_ge (hmin i hi)) (by simpa using hmax i hi)
    rw [he, Finset.sum_empty]
    exact mul_nonneg (C_dyad_pos hb).le (by positivity)
  | succ k ih =>
    let P (i : ι) := ‖Y i - x‖ < 2 * ρ
    have hs := annulus_inverse_sixth (s.filter P) Y x hb hρ
      (fun i hi j hj => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
      (fun i hi => hmin i (Finset.mem_filter.mp hi).1) (fun _ hi => (Finset.mem_filter.mp hi).2)
    have ht := ih (s.filter fun i => ¬P i) (by linarith : b / 2 ≤ 2 * ρ)
      (fun i hi j hj => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
      (fun _ hi => le_of_not_gt (Finset.mem_filter.mp hi).2)
      (fun i hi => by rw [← mul_assoc, ← pow_succ]; exact hmax i (Finset.mem_filter.mp hi).1)
    rw [← Finset.sum_filter_add_sum_filter_not s P]
    apply (add_le_add hs ht).trans_eq
    unfold C_dyad
    rw [mul_inv_rev]
    ring

theorem dyadic_inverse_sixth_bound {ι : Type*} (s : Finset ι) (Y : ι → Point2) (x : Point2)
    {b ρ : ℝ} (hb : 0 < b) (hρ : b / 2 ≤ ρ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b ≤ ‖Y i - Y j‖)
    (hmin : ∀ i ∈ s, ρ ≤ ‖Y i - x‖) :
    ∑ i ∈ s, ‖Y i - x‖⁻¹ ^ 6 ≤ C_dyad b * ρ ^ (-4 : ℝ) := by
  have hp := (half_pos hb).trans_le hρ
  rw [Real.rpow_neg hp.le, Real.rpow_ofNat, ← inv_pow]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    exact mul_nonneg (C_dyad_pos hb).le (by positivity)
  obtain ⟨j, _, hj⟩ := s.exists_max_image (fun i => ‖Y i - x‖) hne
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖Y j - x‖ / ρ) (by norm_num : (1 : ℝ) < 2)
  exact dyadic_truncation Y x hb k s hρ hsep hmin fun i hi =>
    (hj i hi).trans_lt ((div_lt_iff₀ hp).mp hk)

/-! The first cleaning removes endpoints of bad pairs. The second removes their R-neighbors. -/

section Cleaning

variable {N : ℕ} (X : Fin N → Point2) (R δ : ℝ)

def badEndpoints : Finset (Fin N) :=
  Finset.univ.filter (fun i => ∃ j, IsBadPair X (2 * R) δ i j)

def cleanOne : Finset (Fin N) := (badEndpoints X R δ)ᶜ

def cleanTwo : Finset (Fin N) :=
  (cleanOne X R δ).filter (fun i => ∀ j ∈ badEndpoints X R δ, R < ‖X i - X j‖)

theorem badEndpoints_card_le :
    (badEndpoints X R δ).card ≤ (badPairs X (2 * R) δ).card := by
  refine Finset.card_le_card_of_surjOn Prod.fst ?_
  intro i hi
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
  exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩

theorem cleanTwo_subset : cleanTwo X R δ ⊆ cleanOne X R δ := Finset.filter_subset _ _

variable {X R δ}

theorem cleanTwo_ball {i : Fin N} (hi : i ∈ cleanTwo X R δ) (j : Fin N)
    (hj : ‖X j - X i‖ ≤ R) : j ∈ cleanOne X R δ := by
  rw [norm_sub_rev] at hj
  exact Finset.mem_compl.mpr fun hb => (not_lt_of_ge hj) ((Finset.mem_filter.mp hi).2 j hb)

theorem cleanOne_near_shell {i j : Fin N} (hi : i ∈ cleanOne X R δ)
    (hij : i ≠ j) (hd : ‖X i - X j‖ ≤ 2 * R) :
    ∃ m : Node, |‖X i - X j‖ - aStar * Real.sqrt (m.val : ℝ)| < δ := by
  by_contra! h
  exact Finset.mem_compl.mp hi (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, j, hij, hd, h⟩)

theorem cleanOne_sep (hR : 2 * aStar ≤ R) (hδ : 0 < δ) {i : Fin N}
    (hi : i ∈ cleanOne X R δ) (j : Fin N) (hji : j ≠ i) : aStar - δ ≤ ‖X i - X j‖ := by
  by_contra! h
  obtain ⟨m, hm⟩ := cleanOne_near_shell hi hji.symm (by linarith [star_pos])
  have hnode : 1 ≤ Real.sqrt (m.val : ℝ) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast (show 1 ≤ m.val from m.property.1)
  linarith [(abs_lt.mp hm).1, le_mul_of_one_le_right star_pos.le hnode]

theorem cleanOne_uniform_sep (hR : 2 * aStar ≤ R) (hδ : 0 < δ)
    (hsmall : δ ≤ min (aStar / 100) (1 / 100)) {i : Fin N} (hi : i ∈ cleanOne X R δ)
    (j : Fin N) (hji : j ≠ i) : 97 / 100 ≤ ‖X i - X j‖ :=
  le_trans (by linarith [scale_lb, (le_min_iff.mp hsmall).2]) (cleanOne_sep hR hδ hi j hji)

theorem cleanOne_card_le (X : Fin N → Point2) (hR : 2 * aStar ≤ R) (hδ : 0 < δ)
    (hsmall : δ ≤ min (aStar / 100) (1 / 100)) (x : Point2) (r : ℝ) (hr : 0 ≤ r) :
    ((cleanOne X R δ).filter (fun i => ‖X i - x‖ ≤ r)).card ≤ K_pack r := by
  have ha := star_pos
  have hb : aStar / 2 ≤ aStar - δ := by linarith [(le_min_iff.mp hsmall).1]
  have hc := disk_packing_card ((cleanOne X R δ).filter (fun i => ‖X i - x‖ ≤ r)) X x
    ((half_pos ha).trans_le hb) hr
    (fun i hi j _ hij => cleanOne_sep hR hδ (Finset.mem_filter.mp hi).1 j hij.symm)
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hf : 2 * r / (aStar - δ) ≤ 4 * r / aStar := by
    apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * r) (half_pos ha) hb).trans_eq
    ring
  have hb' := (half_pos ha).trans_le hb
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (hc.trans (pow_le_pow_left₀ (by positivity) (add_le_add_left hf 1) 2)).trans
    (Nat.le_ceil _)

theorem cleanTwo_compl_card_le (X : Fin N → Point2) (hR : 2 * aStar ≤ R) (hδ : 0 < δ)
    (hsmall : δ ≤ min (aStar / 100) (1 / 100)) :
    (cleanTwo X R δ)ᶜ.card ≤ (1 + K_pack R) * (badEndpoints X R δ).card := by
  let B := badEndpoints X R δ
  let neighbors (j : Fin N) := (cleanOne X R δ).filter (fun i => ‖X i - X j‖ ≤ R)
  have hs : (cleanTwo X R δ)ᶜ ⊆ B ∪ B.biUnion neighbors := by
    intro i hi
    by_cases hb : i ∈ B
    · exact Finset.mem_union_left _ hb
    refine Finset.mem_union_right _ ?_
    have hc : i ∈ cleanOne X R δ := Finset.mem_compl.mpr hb
    have hn : ¬ ∀ j ∈ B, R < ‖X i - X j‖ :=
      fun h => Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨hc, h⟩)
    push Not at hn
    obtain ⟨j, hj, hd⟩ := hn
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hc, hd⟩⟩
  have hc := B.card_biUnion_le_card_mul neighbors (K_pack R)
    (fun j _ => cleanOne_card_le X hR hδ hsmall (X j) R (by linarith [star_pos]))
  apply (Finset.card_le_card hs).trans
  apply (Finset.card_union_le _ _).trans
  exact (Nat.add_le_add_left hc B.card).trans_eq (by dsimp [B]; ring)

end Cleaning

/-! Both potential estimates use the fixed separation 97/100. -/

def C_far : ℝ := 2 * C_dyad (97 / 100)

def C_pack : ℝ := C_far * (97 / 100 : ℝ) ^ (-4 : ℝ)

theorem C_far_pos : 0 < C_far := mul_pos two_pos (C_dyad_pos (by norm_num))

theorem C_pack_pos : 0 < C_pack := mul_pos C_far_pos (by positivity)

theorem potential_lower (r : ℝ) : -2 * r⁻¹ ^ 6 ≤ ljPotential r := by
  unfold ljPotential
  linarith [show 0 ≤ r⁻¹ ^ 12 by positivity]

theorem abs_potential_upper {r : ℝ} (hr : 1 ≤ r) : |ljPotential r| ≤ 2 * r⁻¹ ^ 6 := by
  have h : r⁻¹ ^ 6 ≤ 1 :=
    pow_le_one₀ (by have := zero_lt_one.trans_le hr; positivity) (inv_le_one_of_one_le₀ hr)
  have hn : 0 ≤ r⁻¹ ^ 6 := by positivity
  refine abs_le.mpr ⟨by simpa only [neg_mul] using potential_lower r, ?_⟩
  unfold ljPotential
  nlinarith [mul_le_of_le_one_right hn h]

section Potential

variable {N : ℕ} {X : Fin N → Point2} {R δ : ℝ}

theorem cleanOne_cross_lower (hR : 2 * aStar ≤ R) (hδ : 0 < δ)
    (hsmall : δ ≤ min (aStar / 100) (1 / 100)) {j : Fin N} (hj : j ∈ badEndpoints X R δ) :
    -C_pack ≤ ∑ i ∈ cleanOne X R δ, ljPotential ‖X i - X j‖ := by
  have hs := dyadic_inverse_sixth_bound (cleanOne X R δ) X (X j)
    (by norm_num : (0 : ℝ) < 97 / 100) (by norm_num : (97 / 100 : ℝ) / 2 ≤ 97 / 100)
    (fun i hi k _ hik => cleanOne_uniform_sep hR hδ hsmall hi k hik.symm)
    (fun i hi => cleanOne_uniform_sep hR hδ hsmall hi j
      (fun h => Finset.mem_compl.mp hi (h ▸ hj)))
  calc
    _ ≤ -2 * ∑ i ∈ cleanOne X R δ, ‖X i - X j‖⁻¹ ^ 6 := by
      unfold C_pack C_far
      linarith only [hs]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun _ _ => potential_lower _

theorem cleanOne_far_tail (X : Fin N → Point2) (hR : 2 * aStar ≤ R) (hδ : 0 < δ)
    (hsmall : δ ≤ min (aStar / 100) (1 / 100)) (i : Fin N) :
    ∑ j ∈ (cleanOne X R δ).filter (fun j => R < ‖X j - X i‖), |ljPotential ‖X i - X j‖| ≤
      C_far * R ^ (-4 : ℝ) := by
  let s := (cleanOne X R δ).filter (fun j => R < ‖X j - X i‖)
  have h1 : 1 ≤ R := by linarith [scale_lb]
  have hs := dyadic_inverse_sixth_bound s X (X i)
    (by norm_num : (0 : ℝ) < 97 / 100) (by linarith : (97 / 100 : ℝ) / 2 ≤ R)
    (fun j hj k _ hjk => cleanOne_uniform_sep hR hδ hsmall (Finset.mem_filter.mp hj).1 k hjk.symm)
    (fun _ hj => (Finset.mem_filter.mp hj).2.le)
  calc
    _ ≤ 2 * ∑ j ∈ s, ‖X j - X i‖⁻¹ ^ 6 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_sub_rev (X i)]
      exact abs_potential_upper (h1.trans (Finset.mem_filter.mp hj).2.le)
    _ ≤ _ := by
      rw [C_far, mul_assoc]
      exact mul_le_mul_of_nonneg_left hs zero_le_two

end Potential

/-! Restricting by an equivalence preserves the double sum, including the empty case. -/

section Energy

variable {N : ℕ} (X : Fin N → Point2)

def restrictConfig (B : Finset (Fin N)) (i : Fin B.card) : Point2 :=
  X (B.equivFin.symm i).val

theorem restrictConfig_injective (hInj : Function.Injective X) (B : Finset (Fin N)) :
    Function.Injective (restrictConfig X B) :=
  hInj.comp (Subtype.val_injective.comp B.equivFin.symm.injective)

theorem erase_diagonal (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) :
    ∑ j ∈ S.erase i, ljPotential ‖X i - X j‖ = ∑ j ∈ S, ljPotential ‖X i - X j‖ := by
  rw [Finset.sum_erase_eq_sub hi]
  simp [ljPotential]

theorem energy_full_sum :
    ljEnergy X = 1 / 2 * ∑ i, ∑ j, ljPotential ‖X i - X j‖ := by
  rw [ljEnergy_eq_half_offDiag_sum]
  simp only [Finset.filter_ne', erase_diagonal X Finset.univ _ (Finset.mem_univ _)]

theorem restrict_sum (B : Finset (Fin N)) (f : Fin N → ℝ) :
    ∑ i, f (B.equivFin.symm i).val = ∑ i ∈ B, f i :=
  (B.equivFin.symm.sum_comp fun j => f j.val).trans (Finset.sum_finset_coe f B)

theorem restrictConfig_energy (B : Finset (Fin N)) :
    ljEnergy (restrictConfig X B) =
      1 / 2 * ∑ i ∈ B, ∑ j ∈ B, ljPotential ‖X i - X j‖ := by
  rw [energy_full_sum]
  congr 1
  rw [← restrict_sum B (fun i => ∑ j ∈ B, ljPotential ‖X i - X j‖)]
  exact Finset.sum_congr rfl fun i _ =>
    restrict_sum B (fun j => ljPotential ‖restrictConfig X B i - X j‖)

theorem energy_split (B : Finset (Fin N)) :
    ljEnergy X =
      1 / 2 * (∑ i ∈ Bᶜ, ∑ j ∈ Bᶜ.erase i, ljPotential ‖X i - X j‖) +
      (∑ i ∈ Bᶜ, ∑ j ∈ B, ljPotential ‖X i - X j‖) + ljEnergy (restrictConfig X B) := by
  let V (i j : Fin N) := ljPotential ‖X i - X j‖
  have hsym : (∑ i ∈ B, ∑ j ∈ Bᶜ, V i j) = ∑ i ∈ Bᶜ, ∑ j ∈ B, V i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      congrArg ljPotential (norm_sub_rev _ _)
  have hdiag : (∑ i ∈ Bᶜ, ∑ j ∈ Bᶜ.erase i, V i j) = ∑ i ∈ Bᶜ, ∑ j ∈ Bᶜ, V i j :=
    Finset.sum_congr rfl fun i hi => erase_diagonal X _ i hi
  rw [energy_full_sum, restrictConfig_energy]
  change 1 / 2 * (∑ i, ∑ j, V i j) =
    1 / 2 * (∑ i ∈ Bᶜ, ∑ j ∈ Bᶜ.erase i, V i j) +
      (∑ i ∈ Bᶜ, ∑ j ∈ B, V i j) + 1 / 2 * ∑ i ∈ B, ∑ j ∈ B, V i j
  rw [hdiag, ← B.sum_compl_add_sum (fun i => ∑ j, V i j)]
  simp only [← B.sum_compl_add_sum (V _), Finset.sum_add_distrib, hsym]
  ring

end Energy

theorem bulk_energy_lower_of_cert (cert : StrictCertificate) {N : ℕ}
    (X : Fin N → Point2) (hInj : Function.Injective X) :
    (N : ℝ) * e_tri Z_A2_6 Z_A2_12 ≤ ljEnergy X := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [energy_full_sum]
  have hminor (u : Point2) (hu : u ≠ 0) :
      f_LJ CposVal CnegVal cert.z u ≤ ljPotential (ℓ * ‖u‖) := by
    simpa only [inv_smul_smul₀ rescaling_pos.ne', norm_smul, Real.norm_eq_abs,
      abs_of_pos rescaling_pos] using cert.hMinorant (ℓ • u) (smul_ne_zero rescaling_pos.ne' hu)
  have h := bochner_lj_lower_bound_rescaled hN X (fun _ _ hij => hInj.ne hij) ℓ rescaling_pos
    (f_LJ CposVal CnegVal cert.z) _ cert.hInt cert.hNonneg cert.hInv hminor
  rw [cert.hZeroGap] at h
  exact (le_div_iff₀' (Nat.cast_pos.mpr hN)).mp h

/-- Subtracting the sharp bulk term on the discarded particles leaves only the cross cost. -/
theorem cleanOne_avg_excess_le (cert : StrictCertificate) {N : ℕ} (X : Fin N → Point2)
    (hInj : Function.Injective X) (hN : 1 ≤ N) {R δ : ℝ} (hR : 2 * aStar ≤ R) (hδ : 0 < δ)
    (hsmall : δ ≤ min (aStar / 100) (1 / 100)) :
    (∑ i ∈ cleanOne X R δ, ((∑ j ∈ (cleanOne X R δ).erase i, ljPotential ‖X i - X j‖) -
      2 * e_tri Z_A2_6 Z_A2_12)) / (N : ℝ) ≤
      2 * (ljEnergy X / (N : ℝ) - e_tri Z_A2_6 Z_A2_12) +
        2 * C_pack * ((badEndpoints X R δ).card / (N : ℝ)) := by
  let B := badEndpoints X R δ
  let C := cleanOne X R δ
  let e := e_tri Z_A2_6 Z_A2_12
  have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbulk := bulk_energy_lower_of_cert cert (restrictConfig X B) (restrictConfig_injective X hInj B)
  have hcross : (B.card : ℝ) * (-C_pack) ≤ ∑ i ∈ C, ∑ j ∈ B, ljPotential ‖X i - X j‖ := by
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun _ hj => cleanOne_cross_lower hR hδ hsmall hj
  have hcard : (C.card : ℝ) + B.card = (N : ℝ) := by
    exact_mod_cast (B.card_compl_add_card.trans (Fintype.card_fin N))
  have hsplit : ljEnergy X =
      1 / 2 * (∑ i ∈ C, ∑ j ∈ C.erase i, ljPotential ‖X i - X j‖) +
      (∑ i ∈ C, ∑ j ∈ B, ljPotential ‖X i - X j‖) + ljEnergy (restrictConfig X B) :=
    energy_split X B
  calc
    _ ≤ (2 * (ljEnergy X - (N : ℝ) * e) + 2 * C_pack * B.card) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hpos.le
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      change (∑ i ∈ C, ∑ j ∈ C.erase i, ljPotential ‖X i - X j‖) - C.card * (2 * e) ≤ _
      change (B.card : ℝ) * e ≤ _ at hbulk
      linarith only [hbulk, hcross, hsplit, congrArg (· * e) hcard]
    _ = _ := by
      dsimp only [e, B]
      field_simp

section Asymptotics

variable (cert : StrictCertificate) (X : ∀ N : ℕ, Fin N → Point2)
  (hInj : ∀ N, Function.Injective (X N))
  (hLim : Tendsto (fun N => ljEnergy (X N) / (N : ℝ)) atTop (𝓝 (e_tri Z_A2_6 Z_A2_12)))

include cert hInj hLim in
theorem badEndpoints_tendsto_zero {R δ : ℝ} (hR : 2 * aStar ≤ R) (hδ : 0 < δ) :
    Tendsto (fun N => ((badEndpoints (X N) R δ).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hpair := pair_excess_tendsto_zero_of_cert cert X hInj hLim
    (by linarith [star_pos] : 0 < 2 * R) hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpair
    (fun N => by positivity) (fun N => ?_)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (badEndpoints_card_le (X N) R δ))
    (Nat.cast_nonneg N)

include cert hInj hLim in
theorem cleanTwo_compl_tendsto {R δ : ℝ} (hR : 2 * aStar ≤ R) (hδ : 0 < δ)
    (hsmall : δ ≤ min (aStar / 100) (1 / 100)) :
    Tendsto (fun N => ((cleanTwo (X N) R δ)ᶜ.card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hu := (badEndpoints_tendsto_zero cert X hInj hLim hR hδ).const_mul (1 + (K_pack R : ℝ))
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun N => by positivity) (fun N => ?_)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
    (Nat.cast_le (α := ℝ)).mpr (cleanTwo_compl_card_le (X N) hR hδ hsmall)

/-- The same cleaning works at every admissible scale and shell tolerance. -/
def cleanEnergyFamily_of_cert : CleanEnergyFamily X where
  C_far := C_far
  hC_far_pos := C_far_pos
  C R δ N := cleanOne (X N) R δ
  G R δ N := cleanTwo (X N) R δ
  G_subset_C R δ N := cleanTwo_subset (X N) R δ
  G_ball_eq_C_ball _ _ _ _ _ _ _ hi := cleanTwo_ball hi
  C_sep _ _ hR hδ _ _ _ hi := cleanOne_sep hR hδ hi
  C_near_shell _ _ _ _ _ _ _ _ hi _ := cleanOne_near_shell hi
  C_card_le _ _ hR hδ hsmall N := cleanOne_card_le (X N) hR hδ hsmall
  C_far_tail _ _ hR hδ hsmall N i _ := cleanOne_far_tail (X N) hR hδ hsmall i
  avg_excess_tendsto R δ hR hδ hsmall := by
    have hmain := (hLim.sub_const (e_tri Z_A2_6 Z_A2_12)).const_mul 2
    have herr := (badEndpoints_tendsto_zero cert X hInj hLim hR hδ).const_mul (2 * C_pack)
    have hu := hmain.add herr
    rw [sub_self, mul_zero, mul_zero, add_zero] at hu
    exact ⟨_, hu, fun N hN => cleanOne_avg_excess_le cert (X N) (hInj N) hN hR hδ hsmall⟩
  G_compl_tendsto _ _ hR hδ hsmall := cleanTwo_compl_tendsto cert X hInj hLim hR hδ hsmall

include cert hInj hLim in
theorem nonempty_cleanEnergyFamily_of_cert : Nonempty (CleanEnergyFamily X) :=
  ⟨cleanEnergyFamily_of_cert cert X hInj hLim⟩

end Asymptotics

end LJStage4
