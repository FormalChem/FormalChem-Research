module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJStage4Defs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LJBochnerKernel Filter MeasureTheory
open LJMod36PoissonDeriv (aStar)
open scoped Classical

noncomputable section

namespace LJStage4

theorem linearIsometryEquiv_point2_eq_rot_or_refl (Q : Point2 ≃ₗᵢ[ℝ] Point2) :
    (∃ α : ℝ, Q = rot2D α) ∨ (∃ α : ℝ, Q = reflX.trans (rot2D α)) := by
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨z, hz⟩ := linear_isometry_complex ((e.trans Q).trans e.symm)
  obtain ⟨α, rfl⟩ := Circle.exp_surjective z
  rcases hz with h | h
  · left
    refine ⟨α, LinearIsometryEquiv.ext fun x => ?_⟩
    simpa only [rot2D, e, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply] using
      congrArg (fun T : ℂ ≃ₗᵢ[ℝ] ℂ => e (T (e.symm x))) h
  · right
    refine ⟨α, LinearIsometryEquiv.ext fun x => ?_⟩
    simpa only [rot2D, reflX, e, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply] using
      congrArg (fun T : ℂ ≃ₗᵢ[ℝ] ℂ => e (T (e.symm x))) h

variable {m N : ℕ}

def localSum (X : Fin N → Point2) (φ : Fin m → Point2 → ℝ) (i : Fin N)
    (Q : Point2 ≃ₗᵢ[ℝ] Point2) : Fin m → ℝ :=
  fun k => ∑ j : Fin N, φ k (Q (X j - X i))

def latticeSum (φ : Fin m → Point2 → ℝ) (Q : Point2 ≃ₗᵢ[ℝ] Point2) : Fin m → ℝ :=
  fun k => ∑' p : ℤ × ℤ, φ k (Q (a2Pt p))

variable {φ : Fin m → Point2 → ℝ} {F : (Fin m → ℝ) → ℝ}

theorem exists_palm_cutoff (hφ : ∀ k, HasCompactSupport (φ k)) :
    ∃ R : ℝ, 0 < R ∧ ∀ k x, R - 1 < ‖x‖ → φ k x = 0 := by
  have hc : IsCompact (⋃ k, tsupport (φ k)) := isCompact_iUnion hφ
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hc.isBounded
  refine ⟨max r 0 + 1, by positivity, fun k x hx => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hb := hr (Set.mem_iUnion.mpr ⟨k, h⟩)
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  linarith [le_max_left r 0]

theorem latticeSum_eq_sum {R : ℝ} (hR : ∀ k x, R - 1 < ‖x‖ → φ k x = 0)
    (Q : Point2 ≃ₗᵢ[ℝ] Point2) (k : Fin m) :
    latticeSum φ Q k = ∑ p ∈ a2BallFinset R, φ k (Q (a2Pt p)) := by
  apply tsum_eq_sum
  intro p hp
  apply hR
  rw [Q.norm_map]
  exact lt_trans (sub_lt_self _ zero_lt_one) (lt_of_not_ge (mt mem_a2BallFinset.mpr hp))

theorem latticeSum_reflX (hφ : ∀ k, HasCompactSupport (φ k))
    (Q : Point2 ≃ₗᵢ[ℝ] Point2) : latticeSum φ (reflX.trans Q) = latticeSum φ Q := by
  obtain ⟨R, _, hR⟩ := exists_palm_cutoff hφ
  funext k
  rw [latticeSum_eq_sum hR, latticeSum_eq_sum hR]
  let J := fun p : ℤ × ℤ => (p.1 + p.2, -p.2)
  have hJ : Function.Involutive J := by rintro ⟨a, b⟩; simp [J]
  have hmem : ∀ p ∈ a2BallFinset R, J p ∈ a2BallFinset R :=
    fun p => (reflX_a2BallFinset R p).mpr
  refine Finset.sum_bij' (fun p _ => J p) (fun p _ => J p) hmem hmem
    (fun p _ => hJ p) (fun p _ => hJ p) ?_
  rintro ⟨a, b⟩ _
  rw [LinearIsometryEquiv.trans_apply, reflX_a2Pt]

theorem continuous_lattice_palm (hφ : ∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k))
    (hF : Continuous F) (Q : Point2 ≃ₗᵢ[ℝ] Point2) :
    Continuous (fun θ => F (latticeSum φ (Q.trans (rot2D θ)))) := by
  obtain ⟨R, _, hR⟩ := exists_palm_cutoff (fun k => (hφ k).2)
  apply hF.comp
  apply continuous_pi
  intro k
  simp only [latticeSum_eq_sum hR, LinearIsometryEquiv.trans_apply]
  exact continuous_finsetSum _ fun p _ => (hφ k).1.comp (continuous_rot2D_apply _)

theorem periodic_lattice_palm (φ : Fin m → Point2 → ℝ) (F : (Fin m → ℝ) → ℝ)
    (Q : Point2 ≃ₗᵢ[ℝ] Point2) :
    Function.Periodic (fun θ => F (latticeSum φ (Q.trans (rot2D θ)))) (2 * Real.pi) := by
  intro θ
  simp only [rot2D_periodic]

theorem intervalIntegrable_lattice_palm (hφ : ∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k))
    (hF : Continuous F) (Q : Point2 ≃ₗᵢ[ℝ] Point2) :
    IntervalIntegrable (fun θ => F (latticeSum φ (Q.trans (rot2D θ)))) volume 0 (2 * Real.pi) :=
  (continuous_lattice_palm hφ hF Q).intervalIntegrable _ _

theorem lattice_palm_integral_eq_of_isometry
    (hφ : ∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k))
    (_hF : Continuous F) (Q : Point2 ≃ₗᵢ[ℝ] Point2) :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), F (latticeSum φ (Q.trans (rot2D θ)))) =
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), F (latticeSum φ (rot2D θ))) := by
  let f := fun θ => F (latticeSum φ (rot2D θ))
  have hp : Function.Periodic f (2 * Real.pi) := by
    simpa only [LinearIsometryEquiv.refl_trans] using
      periodic_lattice_palm φ F (LinearIsometryEquiv.refl ℝ Point2)
  have hs : ∃ α : ℝ, (fun θ => F (latticeSum φ (Q.trans (rot2D θ)))) =
      fun θ => f (α + θ) := by
    rcases linearIsometryEquiv_point2_eq_rot_or_refl Q with ⟨α, rfl⟩ | ⟨α, rfl⟩
    · exact ⟨α, funext fun θ => by rw [rot2D_add]⟩
    · refine ⟨α, funext fun θ => ?_⟩
      rw [← LinearIsometryEquiv.trans_assoc, latticeSum_reflX (fun k => (hφ k).2), rot2D_add]
  obtain ⟨α, hα⟩ := hs
  rw [hα, intervalIntegral.integral_comp_add_left f, add_zero]
  exact congrArg ((2 * Real.pi)⁻¹ * ·) (by simpa only [zero_add] using hp.intervalIntegral_add_eq α 0)

theorem lattice_palm_so2_eq_o2 (hφ : ∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k))
    (hF : Continuous F) :
    ((2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), F (latticeSum φ (rot2D θ))) +
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        F (latticeSum φ (reflX.trans (rot2D θ))))) / 2 =
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), F (latticeSum φ (rot2D θ))) := by
  rw [lattice_palm_integral_eq_of_isometry hφ hF reflX, add_self_div_two]

theorem norm_sum_bound {ι E : Type} [NormedAddCommGroup E] (s : Finset ι)
    (g : ι → E) {M : ℝ} (h : ∀ i ∈ s, ‖g i‖ ≤ M) :
    ‖∑ i ∈ s, g i‖ ≤ (s.card : ℝ) * M := by
  calc
    _ ≤ ∑ _i ∈ s, M := norm_sum_le_of_le _ h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

-- The sup norm ball in Fin m → ℝ is the common compact box for both sums.
theorem matched_sum_control (s : Finset (ℤ × ℤ)) (R : ℝ)
    (ψ : Point2 → Fin m → ℝ) (hψ : Continuous ψ) (hF : Continuous F)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x y : s → Point2, (∀ p, ‖x p‖ ≤ R + 1) → (∀ p, ‖y p‖ ≤ R + 1) →
      (∀ p, dist (x p) (y p) < δ) →
      |F (∑ p, ψ (x p)) - F (∑ p, ψ (y p))| < η := by
  let K := Metric.closedBall (0 : Point2) (R + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  let B := Metric.closedBall (0 : Fin m → ℝ) ((s.card : ℝ) * M)
  have hB : IsCompact B := isCompact_closedBall _ _
  have memK (x : Point2) (hx : ‖x‖ ≤ R + 1) : x ∈ K := by
    simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
  have memB (x : s → Point2) (hx : ∀ p, ‖x p‖ ≤ R + 1) : (∑ p, ψ (x p)) ∈ B := by
    unfold B
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa using norm_sum_bound Finset.univ (fun p => ψ (x p))
      (fun p _ => hM _ (memK _ (hx p)))
  obtain ⟨r, hr, hf⟩ := Metric.uniformContinuousOn_iff.mp
    (hB.uniformContinuousOn_of_continuous hF.continuousOn) η hη
  let t := r / ((s.card : ℝ) + 1)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hψ.continuousOn) t ht
  refine ⟨δ, hδ, fun x y hx hy hxy => ?_⟩
  rw [← Real.dist_eq]
  apply hf _ (memB x hx) _ (memB y hy)
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  calc
    _ ≤ (s.card : ℝ) * t := by
      have h (p : s) : ‖ψ (x p) - ψ (y p)‖ ≤ t := by
        rw [← dist_eq_norm]
        exact (hg _ (memK _ (hx p)) _ (memK _ (hy p)) (hxy p)).le
      simpa using norm_sum_bound Finset.univ (fun p => ψ (x p) - ψ (y p)) (fun p _ => h p)
    _ < ((s.card : ℝ) + 1) * t := by rw [add_mul, one_mul]; exact lt_add_of_pos_right _ ht
    _ = r := mul_div_cancel₀ _ (by positivity)

theorem collar_observable_control
    (hφ : ∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k)) (hF : Continuous F)
    {η : ℝ} (hη : 0 < η) :
    ∃ R > 0, ∃ ε > 0, ε < aStar / 4 ∧
      ∀ {n : ℕ} (X : Fin n → Point2) (i : Fin n), HasCollarBijection X R ε i →
        ∃ Q : Point2 ≃ₗᵢ[ℝ] Point2, ∀ U : Point2 ≃ₗᵢ[ℝ] Point2,
          |F (localSum X φ i U) - F (latticeSum φ (Q.trans U))| < η := by
  obtain ⟨R, hR, hcut⟩ := exists_palm_cutoff (fun k => (hφ k).2)
  let ψ := fun x k => φ k x
  have hψ : Continuous ψ := continuous_pi fun k => (hφ k).1
  obtain ⟨δ, hδ, hcontrol⟩ := matched_sum_control (a2BallFinset R) R ψ hψ hF hη
  have ha : 0 < aStar :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 98 / 100) LJEwaldConstants.a_star_ge_98_100
  let ε := min δ (min (1 / 2) (aStar / 8))
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε₁ : ε ≤ 1 := (min_le_of_right_le (min_le_left _ _)).trans (by norm_num)
  have hεa : ε < aStar / 4 :=
    lt_of_le_of_lt (min_le_of_right_le (min_le_right _ _)) (by linarith)
  refine ⟨R, hR, ε, by unfold ε; positivity, hεa, ?_⟩
  rintro n X i ⟨Q, S, e, hin, hout, _, hmatch⟩
  refine ⟨Q, fun U => ?_⟩
  let x := fun p : a2BallFinset R => U (X (e p).1 - X i)
  let y := fun p : a2BallFinset R => U (Q (a2Pt p.1))
  have hx : localSum X φ i U = ∑ p, ψ (x p) := by
    funext k
    rw [Finset.sum_apply]
    let g := fun j => φ k (U (X j - X i))
    calc
      _ = ∑ j ∈ S, g j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro j _ hj
        apply hcut
        rw [U.norm_map]
        exact lt_of_le_of_lt (by linarith : R - 1 ≤ R - ε) (lt_of_not_ge (mt (hin j) hj))
      _ = ∑ j : S, g j := (Finset.sum_coe_sort S g).symm
      _ = _ := (e.sum_comp (fun j => g j.1)).symm
  have hy : latticeSum φ (Q.trans U) = ∑ p, ψ (y p) := by
    funext k
    rw [Finset.sum_apply, latticeSum_eq_sum hcut]
    exact (Finset.sum_coe_sort _ (fun p => φ k (U (Q (a2Pt p))))).symm
  rw [hx, hy]
  apply hcontrol
  · intro p
    unfold x
    rw [U.norm_map]
    exact (hout _ (e p).2).trans (by linarith)
  · intro p
    unfold y
    rw [U.norm_map, Q.norm_map]
    exact (mem_a2BallFinset.mp p.2).trans (by linarith)
  · intro p
    unfold x y
    rw [U.dist_map, dist_eq_norm]
    exact (hmatch p).trans_le hεδ

theorem empirical_error_bound {n : ℕ} (hn : 1 ≤ n) (s : Finset (Fin n))
    (g : Fin n → ℝ) (c M η : ℝ) (hη : 0 < η)
    (hg : ∀ i, |g i| ≤ M) (hc : |c| ≤ M) (hs : ∀ i ∈ s, |g i - c| ≤ η) :
    |(∑ i, g i) / (n : ℝ) - c| ≤ η + (1 - (s.card : ℝ) / n) * (2 * M) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  let d := fun i => g i - c
  have hcard : s.card ≤ n := by simpa using Finset.card_le_univ s
  have hgood : ‖∑ i ∈ s, d i‖ ≤ (n : ℝ) * η := by
    refine (norm_sum_bound s d (M := η) ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hη.le)
    intro i hi
    exact (Real.norm_eq_abs _).le.trans (hs i hi)
  have hbad : ‖∑ i ∈ sᶜ, d i‖ ≤ ((n : ℝ) - s.card) * (2 * M) := by
    have heq : (sᶜ.card : ℝ) = (n : ℝ) - s.card := by
      rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hcard]
    rw [← heq]
    apply norm_sum_bound
    intro i _
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add (hg i) hc).trans_eq (two_mul M).symm)
  have hid : (∑ i, g i) / (n : ℝ) - c = (∑ i, d i) / (n : ℝ) := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn'.ne']
  rw [hid, abs_div, abs_of_pos hn', div_le_iff₀ hn', ← Real.norm_eq_abs,
    ← s.sum_add_sum_compl d]
  refine (norm_add_le _ _).trans ((add_le_add hgood hbad).trans_eq ?_)
  field_simp

variable {X : ∀ n : ℕ, Fin n → Point2}

theorem tendsto_empirical_of_collar
    (hCollar : ∀ R > 0, ∀ ε > 0, ε < aStar / 4 →
      Tendsto (fun n => (((Finset.univ : Finset (Fin n)).filter
        (fun i => HasCollarBijection (X n) R ε i)).card : ℝ) / (n : ℝ)) atTop (nhds 1))
    (g : ∀ n, Fin n → ℝ) (c M : ℝ) (hg : ∀ n i, |g n i| ≤ M) (hc : |c| ≤ M)
    (hclose : ∀ η > 0, ∃ R > 0, ∃ ε > 0, ε < aStar / 4 ∧
      ∀ n i, HasCollarBijection (X n) R ε i → |g n i - c| ≤ η) :
    Tendsto (fun n => (∑ i, g n i) / (n : ℝ)) atTop (nhds c) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨R, hR, ε, hε, ha, hs⟩ := hclose (η / 2) (half_pos hη)
  let s := fun n => (Finset.univ : Finset (Fin n)).filter
    (fun i => HasCollarBijection (X n) R ε i)
  have ht : Tendsto (fun n => η / 2 + (1 - ((s n).card : ℝ) / n) * (2 * M))
      atTop (nhds (η / 2 + (1 - 1) * (2 * M))) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.sub (hCollar R hR ε hε ha)).mul_const _)
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds (by linarith :
    η / 2 + (1 - 1) * (2 * M) < η))] with n hn hlt
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (empirical_error_bound hn (s n) (g n) c M _ (half_pos hη) (hg n) hc
    (fun i hi => hs n i (Finset.mem_filter.mp hi).2)) hlt

theorem abs_rotation_average_le {f : ℝ → ℝ} {M : ℝ} (h : ∀ θ, |f θ| ≤ M) :
    |(2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ)| ≤ M := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (f := f)
    (a := 0) (b := 2 * Real.pi) (C := M) (fun θ _ => (Real.norm_eq_abs _).le.trans (h θ))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hp] at hi
  rw [abs_mul, abs_inv, abs_of_pos hp, inv_mul_le_iff₀' hp]
  exact hi

theorem intervalIntegrable_local_palm (hφ : ∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k))
    (hF : Continuous F) (Y : Fin N → Point2) (i : Fin N) :
    IntervalIntegrable (fun θ => F (localSum Y φ i (rot2D θ))) volume 0 (2 * Real.pi) := by
  apply Continuous.intervalIntegrable
  apply hF.comp
  apply continuous_pi
  intro k
  exact continuous_finsetSum _ fun j _ => (hφ k).1.comp (continuous_rot2D_apply _)

/-- Theorem 4.3(a). Only the values of F on the lattice orbit must agree. -/
theorem palm_o2_invariant_of_collar
    (hCollar : ∀ R > 0, ∀ ε > 0, ε < aStar / 4 →
      Tendsto (fun n => (((Finset.univ : Finset (Fin n)).filter
        (fun i => HasCollarBijection (X n) R ε i)).card : ℝ) / (n : ℝ)) atTop (nhds 1))
    (hφ : ∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k))
    (hF : Continuous F) (hbounded : ∃ M, ∀ u, |F u| ≤ M)
    (hInv : ∀ Q : Point2 ≃ₗᵢ[ℝ] Point2,
      F (latticeSum φ Q) = F (latticeSum φ (LinearIsometryEquiv.refl ℝ Point2))) :
    Tendsto (fun n => (∑ i : Fin n,
      F (localSum (X n) φ i (LinearIsometryEquiv.refl ℝ Point2))) / (n : ℝ))
      atTop (nhds (F (latticeSum φ (LinearIsometryEquiv.refl ℝ Point2)))) := by
  obtain ⟨M, hM⟩ := hbounded
  refine tendsto_empirical_of_collar hCollar
    (fun n i => F (localSum (X n) φ i (LinearIsometryEquiv.refl ℝ Point2))) _ M
    (fun _ _ => hM _) (hM _) ?_
  intro η hη
  obtain ⟨R, hR, ε, hε, ha, hs⟩ := collar_observable_control hφ hF hη
  refine ⟨R, hR, ε, hε, ha, fun n i hi => ?_⟩
  obtain ⟨Q, hQ⟩ := hs (X n) i hi
  have h := hQ (LinearIsometryEquiv.refl ℝ Point2)
  rw [LinearIsometryEquiv.trans_refl, hInv Q] at h
  exact h.le

/-- Theorem 4.3(b). Rotation averaging removes the dependence on each local frame. -/
theorem palm_so2_averaged_of_collar
    (hCollar : ∀ R > 0, ∀ ε > 0, ε < aStar / 4 →
      Tendsto (fun n => (((Finset.univ : Finset (Fin n)).filter
        (fun i => HasCollarBijection (X n) R ε i)).card : ℝ) / (n : ℝ)) atTop (nhds 1))
    (hφ : ∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k))
    (hF : Continuous F) (hbounded : ∃ M, ∀ u, |F u| ≤ M) :
    Tendsto (fun n => (∑ i : Fin n, (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F (localSum (X n) φ i (rot2D θ)))) / (n : ℝ))
      atTop (nhds ((2 * Real.pi)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), F (latticeSum φ (rot2D θ))))) := by
  obtain ⟨M, hM⟩ := hbounded
  refine tendsto_empirical_of_collar hCollar
    (fun n i => (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F (localSum (X n) φ i (rot2D θ)))) _ M
    (fun _ _ => abs_rotation_average_le (fun _ => hM _))
    (abs_rotation_average_le (fun _ => hM _)) ?_
  intro η hη
  obtain ⟨R, hR, ε, hε, ha, hs⟩ := collar_observable_control hφ hF hη
  refine ⟨R, hR, ε, hε, ha, fun n i hi => ?_⟩
  obtain ⟨Q, hQ⟩ := hs (X n) i hi
  rw [← lattice_palm_integral_eq_of_isometry hφ hF Q, ← mul_sub,
    ← intervalIntegral.integral_sub (intervalIntegrable_local_palm hφ hF (X n) i)
      (intervalIntegrable_lattice_palm hφ hF Q)]
  exact abs_rotation_average_le (fun θ => (hQ (rot2D θ)).le)

end LJStage4
