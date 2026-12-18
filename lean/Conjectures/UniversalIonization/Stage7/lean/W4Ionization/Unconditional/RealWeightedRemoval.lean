import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealEigenstate
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.Variational.BindingNuclearSum

namespace W4Ionization.Unconditional

open MeasureTheory Filter OAI.CoulombAtom
open scoped Topology InnerProductSpace ContDiff

noncomputable section
variable {N n : ℕ}
set_option maxHeartbeats 1250000
attribute [-simp] graphComponent_apply
attribute [local irreducible] graphComponent graphFormVector FermionMultiplier.apply
  coulombFormOperator fermionGraph weakGraph fermionGraphValue energy formEnergy

/-- Product rule expansion of the kinetic density, before the factor 1/2. -/
def betaKinetic (β : ℝ) (y : Space) (a : Fin 3) (u v : ℂ) : ℝ :=
  (β + ‖y‖ ^ 2) * ‖v‖ ^ 2 + 2 * y a * (⟪u, v⟫_ℂ).re

def qBeta (Z β : ℝ) (f : Space → ℂ) : ℝ :=
  1/2 * (∑ a, ∫ y, betaKinetic β y a (f y) (lineDeriv ℝ f y (spaceDirections a))) -
    Z * β * ∫ y, ‖f y‖ ^ 2 / ‖y‖

def qBetaScreened (Z β : ℝ) (S : ℝ → ℝ) (f : Space → ℂ) : ℝ :=
  qBeta Z β f + ∫ y, S ‖y‖ * ‖f y‖ ^ 2

def qBetaAt (Z β : ℝ) (ψ : FormVector N) (i : Fin N) : ℝ :=
  1/2 * (∑ s, ∑ a, ∫ x, betaKinetic β (x i) a (ψ.value s x) (ψ.gradient s i a x)) -
    Z * β * (∑ s, ∫ x, ‖ψ.value s x‖ ^ 2 / ‖x i‖)

def qBetaScreenedAt (Z β : ℝ) (S : ℝ → ℝ) (ψ : FormVector N) (i : Fin N) : ℝ :=
  qBetaAt Z β ψ i + ∑ s, ∫ x, S ‖x i‖ * ‖ψ.value s x‖ ^ 2

def qBetaSum (Z β : ℝ) (F : fermionGraph N) : ℝ :=
  ∑ i, qBetaAt Z β (graphFormVector F) i

def qBetaScreenedSum (Z β : ℝ) (S : ℝ → ℝ) (F : fermionGraph N) : ℝ :=
  ∑ i, qBetaScreenedAt Z β S (graphFormVector F) i

private theorem complex_square (c t : ℝ) (u v : ℂ) :
    ‖(c : ℂ)*v + (t : ℂ)*u‖^2 =
      c^2*‖v‖^2 + 2*c*t*(⟪u,v⟫_ℂ).re + t^2*‖u‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, RCLike.inner_apply,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem betaKinetic_sqrt {β : ℝ} (hβ : 0 < β) (y : Space) (a : Fin 3) (u v : ℂ) :
    betaKinetic β y a u v =
      ‖(Real.sqrt (β + ‖y‖^2) : ℂ) * v + ((y a / Real.sqrt (β + ‖y‖^2) : ℝ) : ℂ) * u‖^2 -
        (y a)^2 / (β + ‖y‖^2) * ‖u‖^2 := by
  have h : 0 < β + ‖y‖^2 := by positivity
  rw [complex_square, div_pow, Real.sq_sqrt h.le, add_sub_cancel_right]
  have hh : 2 * Real.sqrt (β + ‖y‖^2) * (y a / Real.sqrt (β + ‖y‖^2)) = 2 * y a := by
    have := (Real.sqrt_pos.mpr h).ne'
    field_simp
  rw [hh]
  rfl

theorem sqrt_weight_lineDeriv {β : ℝ} (hβ : 0 < β) {f : Space → ℂ}
    (y : Space) (hf : DifferentiableAt ℝ f y) (a : Fin 3) :
    lineDeriv ℝ (fun x => (Real.sqrt (β + ‖x‖^2) : ℂ) * f x) y (spaceDirections a) =
      (Real.sqrt (β + ‖y‖^2) : ℂ) * lineDeriv ℝ f y (spaceDirections a) +
        ((y a / Real.sqrt (β + ‖y‖^2) : ℝ) : ℂ) * f y := by
  have hd := (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add β).sqrt
    (show β + ‖y‖^2 ≠ 0 by positivity))
  have hc := (Complex.ofRealCLM.hasFDerivAt.comp y hd).mul hf.hasFDerivAt
  have hl := (hc.hasLineDerivAt (spaceDirections a)).lineDeriv
  rw [hf.lineDeriv_eq_fderiv]
  refine hl.trans ?_
  simp [spaceDirections, EuclideanSpace.inner_single_right, smul_eq_mul]
  ring

theorem betaKinetic_gradient {β : ℝ} (hβ : 0 < β) {f : Space → ℂ}
    (y : Space) (hf : DifferentiableAt ℝ f y) :
    (∑ a, betaKinetic β y a (f y) (lineDeriv ℝ f y (spaceDirections a))) =
      (∑ a, ‖lineDeriv ℝ (fun x => (Real.sqrt (β + ‖x‖^2) : ℂ) * f x)
        y (spaceDirections a)‖^2) - ‖y‖^2 / (β + ‖y‖^2) * ‖f y‖^2 := by
  simp_rw [sqrt_weight_lineDeriv hβ y hf, betaKinetic_sqrt hβ]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]

theorem tailMass_tendsto_zero (F : fermionGraph N) : Tendsto (tailMass F) atTop (𝓝 0) := by
  have ht (s : Spins N) : Tendsto (fun k => ∫ x, (if truncationRadius k < ‖x‖ then (1 : ℝ) else 0) *
      ‖graphComponent s none F x‖ ^ 2) atTop (𝓝 (∫ _ : Configuration N, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖graphComponent s none F x‖ ^ 2)
    · exact fun k => (tail_integrable F k s).aestronglyMeasurable
    · exact graph_sq_integrable F s
    · intro k
      exact Eventually.of_forall fun x => by split <;> simp
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      filter_upwards [eventually_ge_atTop m] with k hk
      have h : ‖x‖ ≤ truncationRadius k := by
        unfold truncationRadius
        linarith [show (m:ℝ) ≤ k by exact_mod_cast hk]
      simp [not_lt.mpr h]
  unfold tailMass weightedMass
  simpa only [integral_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun s _ => ht s)

theorem cutState_mass_tendsto (F : fermionGraph N) (hn : ‖fermionGraphValue N F‖ ^ 2 = 1) :
    Tendsto (fun k => ‖fermionGraphValue N (cutState F k)‖ ^ 2) atTop (𝓝 1) := by
  have ht := truncateForm_mass_tendsto (graphFormVector_sobolev F)
  have hm : formMass (graphFormVector F) = 1 := by
    simp only [formMass, graphFormVector_value_eq, graph_mass_integral, hn]
  rw [hm] at ht
  apply ht.congr'
  refine Eventually.of_forall fun k => ?_
  dsimp only
  rw [← graph_mass_integral]
  apply Finset.sum_congr rfl
  intro s _
  apply integral_congr_ae
  filter_upwards [cutState_value_sq F k s] with x hx
  change ‖((truncationMultiplier N k).value x : ℂ) * (graphFormVector F).value s x‖^2 = _
  rw [scaled_norm_sq, graphFormVector_value_eq, hx]

theorem truncation_derivative_scaled (k : ℕ) (x : Configuration N) (i : Fin N) (a : Fin 3) :
    |lineDeriv ℝ (truncationMultiplier N k).value x (direction i a)| ≤
      Real.pi * smoothTransitionBound / truncationRadius k := by
  change |lineDeriv ℝ (spatialProductValue _ _) x (direction i a)| ≤ _
  rw [spatialProduct_derivative, abs_mul]
  have hprod := spatial_product_sub_bound
    (radialCut 0 (truncationRadius_pos k).le (truncationRadius_pos k))
    (radialCut_partition 0 (truncationRadius_pos k).le (truncationRadius_pos k))
    (fun _ : Fin N => 0) x (Finset.univ.erase i)
  apply (mul_le_mul_of_nonneg_right hprod (abs_nonneg _)).trans
  rw [one_mul]
  change |lineDeriv ℝ (fun z => Real.cos (radialPhase 0 (truncationRadius k)
    (truncationRadius k) z)) (x i) (spaceDirections a)| ≤ _
  rw [radial_cos_derivative, abs_mul, abs_neg]
  apply (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans
  rw [one_mul]
  exact radialPhase_derivative_le 0 (truncationRadius_pos k).le (truncationRadius_pos k) (x i) a

def quadWeight (β : ℝ) (x : Configuration N) : ℝ := β + ∑ i, ‖x i‖ ^ 2

private theorem quadWeight_smooth (β : ℝ) : ContDiff ℝ ∞ (quadWeight (N := N) β) :=
  contDiff_const.add (ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ (fun _ : Fin N => Space) i))

theorem quadWeight_derivative (β : ℝ) (x : Configuration N) (i : Fin N) (a : Fin 3) :
    lineDeriv ℝ (quadWeight β) x (direction i a) = 2 * x i a := by
  have hd := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) j x).norm_sq).const_add β
  change HasFDerivAt (quadWeight β) _ x at hd
  rw [hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv, sum_apply,
    Finset.sum_eq_single i]
  · simp [direction, EuclideanSpace.inner_single_right]
  · intro j _ hj; simp [direction, hj]
  · simp


private theorem truncation_compact (N k : ℕ) :
    HasCompactSupport (truncationMultiplier N k).value := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Configuration N) (2 * truncationRadius k))
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
    (mul_nonneg (by norm_num) (truncationRadius_pos k).le)]
  intro i
  exact le_of_not_gt fun h => hx (truncation_value_zero k x i h.le)

private def compactMultiplier (p : Configuration N → ℝ) (hp : ContDiff ℝ ∞ p)
    (hc : HasCompactSupport p) (hs : ∀ (π : Equiv.Perm (Fin N)) x, p (x ∘ π) = p x) :
    FermionMultiplier N where
  value := p
  regular := hp
  symmetric := hs
  bound := by simpa only [Real.norm_eq_abs] using hc.exists_bound_of_continuous hp.continuous
  gradient_bound := by
    intro i
    simp_rw [show ∀ x, lineDeriv ℝ p x (sectorDirections N i) = fderiv ℝ p x (sectorDirections N i) from
      fun x => (hp.differentiable (by simp) x).lineDeriv_eq_fderiv]
    have hk : HasCompactSupport (fun x => fderiv ℝ p x (sectorDirections N i)) :=
      (hc.fderiv ℝ).comp_left (g := fun A : Configuration N →L[ℝ] ℝ =>
        A (sectorDirections N i)) (by simp)
    simpa only [Real.norm_eq_abs] using hk.exists_bound_of_continuous
      ((hp.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- A smooth bounded weight equal to the quadratic polynomial throughout the cut region. -/
def weightMultiplier (N : ℕ) (β : ℝ) (k : ℕ) : FermionMultiplier N :=
  let m := 2*k + 2
  compactMultiplier (fun x => (truncationMultiplier N m).value x * quadWeight β x)
    ((truncationMultiplier N m).regular.mul (quadWeight_smooth β))
    (truncation_compact N m).mul_right (by
      intro π x
      rw [(truncationMultiplier N m).symmetric]
      simp only [quadWeight, Function.comp_apply, Equiv.sum_comp π (fun i => ‖x i‖^2)])

theorem weightMultiplier_eq (β : ℝ) (k : ℕ) (x : Configuration N)
    (hx : ∀ i, ‖x i‖ ≤ 2 * truncationRadius k + 1) :
    (weightMultiplier N β k).value x = quadWeight β x := by
  change (truncationMultiplier N (2*k+2)).value x * _ = _
  rw [truncation_value_one _ x (fun i => (hx i).trans (by unfold truncationRadius; push_cast; linarith)),
    one_mul]

theorem weightMultiplier_derivative (β : ℝ) (k : ℕ) (x : Configuration N)
    (hx : ∀ i, ‖x i‖ ≤ 2 * truncationRadius k) (i : Fin N) (a : Fin 3) :
    lineDeriv ℝ (weightMultiplier N β k).value x (direction i a) = 2 * x i a := by
  have he : (weightMultiplier N β k).value =ᶠ[𝓝 x] quadWeight β := by
    have hn : ∀ᶠ y : Configuration N in 𝓝 x, ∀ j, ‖y j‖ ≤ 2 * truncationRadius k + 1 :=
      eventually_all.mpr fun j => (((continuous_apply j).norm.tendsto x).eventually
        (eventually_lt_nhds ((hx j).trans_lt (lt_add_one _)))).mono fun _ h => h.le
    exact hn.mono fun y hy => weightMultiplier_eq β k y hy
  rw [he.lineDeriv_eq (𝕜 := ℝ), quadWeight_derivative]

def doubleCut (k : ℕ) (p : FermionMultiplier N) : FermionMultiplier N :=
  let χ := truncationMultiplier N k
  compactMultiplier (fun x => χ.value x * (χ.value x * p.value x))
    (χ.regular.mul (χ.regular.mul p.regular)) (truncation_compact N k).mul_right
    (fun π x => by rw [χ.symmetric, p.symmetric])

theorem doubleCut_derivative (k : ℕ) (p : FermionMultiplier N) (x v : Configuration N) :
    let χ := (truncationMultiplier N k).value
    lineDeriv ℝ (doubleCut k p).value x v =
      2 * χ x * p.value x * lineDeriv ℝ χ x v + χ x ^ 2 * lineDeriv ℝ p.value x v := by
  let χ := truncationMultiplier N k
  change lineDeriv ℝ (fun y => χ.value y * (χ.value y * p.value y)) x v = _
  rw [smooth_lineDeriv_mul χ.regular (χ.regular.mul p.regular),
    smooth_lineDeriv_mul χ.regular p.regular]
  dsimp [χ]
  ring

theorem complex_weighted_commutator (w dw c dc : ℝ) (u v : ℂ) :
    let du := (c : ℂ) * v + (dc : ℂ) * u
    let dwu := (w : ℂ) * du + (dw : ℂ) * ((c : ℂ)*u)
    let dq := ((c * (c*w) : ℝ) : ℂ) * v + ((2*c*w*dc + c^2*dw : ℝ) : ℂ)*u
    (⟪dwu, du⟫_ℂ).re - (⟪dq, v⟫_ℂ).re = (w*dc^2 + c*dw*dc)*‖u‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, RCLike.inner_apply,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring


def commutatorWeight (k : ℕ) (p : FermionMultiplier N) (i : Fin N) (a : Fin 3)
    (x : Configuration N) : ℝ :=
  let χ := (truncationMultiplier N k).value
  let dc := lineDeriv ℝ χ x (direction i a)
  p.value x * dc^2 + χ x * lineDeriv ℝ p.value x (direction i a) * dc

private theorem commutator_kinetic (k : ℕ) (p : FermionMultiplier N) (F : fermionGraph N)
    (s : Spins N) (i : Fin N) (a : Fin 3) :
    (⟪graphComponent s (some (i,a)) (p.apply (cutState F k)),
      graphComponent s (some (i,a)) (cutState F k)⟫_ℂ).re -
      (⟪graphComponent s (some (i,a)) ((doubleCut k p).apply F),
        graphComponent s (some (i,a)) F⟫_ℂ).re =
      ∫ x, commutatorWeight k p i a x * ‖graphComponent s none F x‖^2 := by
  have h₁ := (L2.integrable_inner (𝕜 := ℂ)
    (graphComponent s (some (i,a)) (p.apply (cutState F k)))
    (graphComponent s (some (i,a)) (cutState F k))).re
  have h₂ := (L2.integrable_inner (𝕜 := ℂ)
    (graphComponent s (some (i,a)) ((doubleCut k p).apply F))
    (graphComponent s (some (i,a)) F)).re
  simp only [RCLike.re_eq_complex_re] at h₁ h₂
  simp only [l2_inner_re]
  rw [← integral_sub h₁ h₂]
  apply integral_congr_ae
  unfold cutState
  let χ := truncationMultiplier N k
  filter_upwards [p.apply_gradient (χ.apply F) s i a, χ.apply_gradient F s i a,
    χ.apply_value F s, (doubleCut k p).apply_gradient F s i a] with x hp hd hv hq
  dsimp only [χ] at hp hd hv
  simp only [hp, hd, hv, hq, doubleCut_derivative]
  exact complex_weighted_commutator (p.value x) (lineDeriv ℝ p.value x (direction i a))
    (χ.value x) (lineDeriv ℝ χ.value x (direction i a))
    (graphComponent s none F x) (graphComponent s (some (i,a)) F x)

private theorem doubleCut_mass (k : ℕ) (p : FermionMultiplier N) (F : fermionGraph N)
    (s : Spins N) (D : Configuration N → ℝ) :
    (∫ x, p.value x * (‖graphComponent s none (cutState F k) x‖^2 / D x)) =
      ∫ x, (doubleCut k p).value x * (‖graphComponent s none F x‖^2 / D x) := by
  apply integral_congr_ae
  filter_upwards [cutState_value_sq F k s] with x hx
  rw [hx]
  change _ = ((truncationMultiplier N k).value x *
    ((truncationMultiplier N k).value x * p.value x)) * _
  ring

def commutatorError (k : ℕ) (p : FermionMultiplier N) (F : fermionGraph N) : ℝ :=
  1/2 * ∑ s, ∑ i, ∑ a, ∫ x, commutatorWeight k p i a x * ‖graphComponent s none F x‖^2

theorem weighted_commutator {Z e : ℝ} {F : fermionGraph N} (hF : WeakEigen Z e F)
    (k : ℕ) (p : FermionMultiplier N) :
    (⟪p.apply (cutState F k), coulombFormOperator Z N (cutState F k)⟫_ℂ).re -
      e * weightedMass (cutState F k) p.value = commutatorError k p F := by
  have hm : weightedMass (cutState F k) p.value = weightedMass F (doubleCut k p).value := by
    apply Finset.sum_congr rfl
    intro s _
    simpa only [div_one] using doubleCut_mass k p F s (fun _ => 1)
  have hn (s : Spins N) (i : Fin N) := doubleCut_mass k p F s (fun x => ‖x i‖)
  have hd (s : Spins N) (i j : Fin N) := doubleCut_mass k p F s (fun x => ‖x i - x j‖)
  simp only [hm, ← hF.smooth_pairing (doubleCut k p), p.operator_weighted_pairing,
    (doubleCut k p).operator_weighted_pairing]
  simp only [hn, hd, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, ← mul_sub,
    ← Finset.sum_sub_distrib, commutator_kinetic, commutatorError]

def removalErrorPerDirection (β : ℝ) (N : ℕ) : ℝ :=
  (β + 4*N) * (Real.pi * smoothTransitionBound)^2 + 4 * (Real.pi * smoothTransitionBound)

def removalConstant (β : ℝ) (N : ℕ) : ℝ := 1/2 * (N * (3 * removalErrorPerDirection β N))

private theorem scalar_error_bound {B R w t c dc : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hw : |w| ≤ B*R^2) (ht : |t| ≤ 4*R) (hc : |c| ≤ 1)
    {D : ℝ} (hD : 0 < D) (hd : |dc| ≤ D/R) :
    |w*dc^2 + c*t*dc| ≤ B*D^2 + 4*D := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_pow, abs_mul, abs_mul]
  apply add_le_add
  · refine (mul_le_mul hw (pow_le_pow_left₀ (abs_nonneg _) hd 2)
      (sq_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  · refine (mul_le_mul (mul_le_mul hc ht (abs_nonneg _) zero_le_one) hd
      (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp

theorem commutatorWeight_bound {β : ℝ} (hβ : 0 < β) (k : ℕ) (i : Fin N) (a : Fin 3)
    (x : Configuration N) :
    |commutatorWeight k (weightMultiplier N β k) i a x| ≤ removalErrorPerDirection β N *
      (if truncationRadius k < ‖x‖ then 1 else 0) := by
  have hD := mul_pos Real.pi_pos smoothTransitionBound_pos
  have hR := truncationRadius_pos k
  unfold commutatorWeight removalErrorPerDirection
  by_cases h : truncationRadius k < ‖x‖
  · rw [ite_eq_left h, mul_one]
    by_cases hx : ∀ j, ‖x j‖ ≤ 2 * truncationRadius k
    · rw [weightMultiplier_eq β k x (fun j => (hx j).trans (le_add_of_nonneg_right zero_le_one)),
        weightMultiplier_derivative β k x hx]
      apply scalar_error_bound (by positivity) hR _ _ (truncation_value_le_one k x)
        hD (truncation_derivative_scaled k x i a)
      · unfold quadWeight
        rw [abs_of_nonneg (by positivity : 0 ≤ β + ∑ j, ‖x j‖ ^ 2)]
        have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hx j) 2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
        have h1 := pow_le_pow_left₀ zero_le_one (truncationRadius_one_le k) 2
        linarith [mul_le_mul_of_nonneg_left h1 hβ.le]
      · have ha : |x i a| ≤ ‖x i‖ := by
          simpa using (PiLp.norm_apply_le (x i) a)
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        linarith [hx i]
    · push Not at hx
      obtain ⟨j, hj⟩ := hx
      simp only [truncation_gradient_zero k x j i a hj, zero_pow (by decide : 2 ≠ 0),
        mul_zero, add_zero, abs_zero]
      positivity
  · have hi := (norm_le_pi_norm x i).trans (not_lt.mp h)
    simp [h, truncation_derivative_zero k x i a hi]

theorem commutatorError_le {β : ℝ} (hβ : 0 < β) (k : ℕ) (F : fermionGraph N) :
    commutatorError k (weightMultiplier N β k) F ≤ removalConstant β N * tailMass F k := by
  let p := weightMultiplier N β k
  let C := removalErrorPerDirection β N
  have hi (s : Spins N) (i : Fin N) (a : Fin 3) :
      (∫ x, commutatorWeight k p i a x * ‖graphComponent s none F x‖^2) ≤
        C * (∫ x, (if truncationRadius k < ‖x‖ then (1:ℝ) else 0) *
          ‖graphComponent s none F x‖^2) := by
    have hc := (truncationMultiplier N k).toSmoothMultiplier.derivative_continuous (i,a)
    have hp := p.toSmoothMultiplier.derivative_continuous (i,a)
    have hcont : Continuous (commutatorWeight k p i a) :=
      (p.regular.continuous.mul (hc.pow 2)).add
        (((truncationMultiplier N k).regular.continuous.mul hp).mul hc)
    have hdom := (tail_integrable F k s).const_mul C
    have hb (x : Configuration N) :
        ‖commutatorWeight k p i a x * ‖graphComponent s none F x‖^2‖ ≤
          C * ((if truncationRadius k < ‖x‖ then (1:ℝ) else 0) * ‖graphComponent s none F x‖^2) := by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (commutatorWeight_bound hβ k i a x) (sq_nonneg _)
    rw [← integral_const_mul]
    apply integral_mono (hdom.mono' (hcont.aestronglyMeasurable.mul
      (graph_sq_integrable F s).aestronglyMeasurable) (Eventually.of_forall hb)) hdom
    intro x
    have hx := hb x
    rw [Real.norm_eq_abs] at hx
    exact (le_abs_self _).trans hx
  have hh := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
    Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun a _ => hi s i a
  unfold commutatorError removalConstant tailMass weightedMass
  apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.mul_sum, C, mul_assoc]


def cappedSquare (k : ℕ) (y : Space) : ℝ := min (‖y‖^2) (4 * truncationRadius k ^ 2)

def coordWeight (k : ℕ) (i : Fin N) (x : Configuration N) : ℝ := cappedSquare k (x i)

theorem cappedSquare_nonneg (k : ℕ) (y : Space) : 0 ≤ cappedSquare k y :=
  le_min (sq_nonneg _) (by positivity)

theorem cappedSquare_bound (k : ℕ) (y : Space) : ‖cappedSquare k y‖ ≤ 4 * truncationRadius k ^ 2 := by
  rw [Real.norm_of_nonneg (cappedSquare_nonneg k y)]
  exact min_le_right _ _

theorem coordWeight_continuous (k : ℕ) (i : Fin N) : Continuous (coordWeight k i) :=
  ((continuous_apply i).norm.pow 2).min continuous_const

theorem coordWeight_bound (k : ℕ) (i : Fin N) (x : Configuration N) :
    ‖coordWeight k i x‖ ≤ 4 * truncationRadius k ^ 2 := cappedSquare_bound k _

theorem coordWeight_eq (k : ℕ) (i : Fin N) (x : Configuration N) (hx : ‖x i‖ ≤ 2 * truncationRadius k) :
    coordWeight k i x = ‖x i‖ ^ 2 :=
  min_eq_left (by linarith [pow_le_pow_left₀ (norm_nonneg _) hx 2])

theorem deleted_core_lower {Z e : ℝ} (hZ : 0 ≤ Z) (he : e ≤ energy Z n)
    (u : fermionGraph (n+1)) (k : ℕ) (i : Fin (n+1)) :
    e * weightedMass u (coordWeight k i) ≤ weightedCoreDensity Z u i (coordWeight k i) := by
  refine (mul_le_mul_of_nonneg_right he
    (weightedMass_nonneg u (fun x => cappedSquare_nonneg k (x i)))).trans ?_
  exact weighted_core_coordinate u hZ i (cappedSquare k)
    ((continuous_norm.pow 2).min continuous_const) (cappedSquare_nonneg k) (cappedSquare_bound k)

/-- The state and each weak partial derivative vanish off the same closed box. -/
theorem cut_support (F : fermionGraph N) (k : ℕ) (s : Spins N) :
    ∀ᵐ x, (¬ ∀ j, ‖x j‖ ≤ 2 * truncationRadius k) →
      graphComponent s none (cutState F k) x = 0 ∧
      ∀ i a, graphComponent s (some (i,a)) (cutState F k) x = 0 := by
  let χ := truncationMultiplier N k
  filter_upwards [χ.apply_value F s, ae_all_iff.mpr fun i => ae_all_iff.mpr
    fun a => χ.apply_gradient F s i a] with x hv hg
  intro hx
  push Not at hx
  obtain ⟨j, hj⟩ := hx
  unfold cutState
  constructor
  · rw [hv, show χ.value x = 0 from truncation_value_zero k x j hj.le]
    simp
  · intro i a
    rw [hg i a, show χ.value x = 0 from truncation_value_zero k x j hj.le,
      show lineDeriv ℝ χ.value x (direction i a) = 0 from truncation_gradient_zero k x j i a hj]
    simp

private theorem weight_split (β : ℝ) (k : ℕ) (f : Configuration N → ℝ)
    (hf : Integrable f) (hs : ∀ᵐ x, (¬ ∀ j, ‖x j‖ ≤ 2 * truncationRadius k) → f x = 0) :
    (∫ x, (weightMultiplier N β k).value x * f x) =
      β * (∫ x, f x) + ∑ i, ∫ x, coordWeight k i x * f x := by
  have hi (i : Fin N) := weighted_integrable hf (coordWeight_continuous k i) (coordWeight_bound k i)
  rw [← integral_const_mul, ← integral_finsetSum _ (fun i _ => hi i),
    ← integral_add (hf.const_mul _) (integrable_finsetSum _ (fun i _ => hi i))]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  by_cases h : ∀ j, ‖x j‖ ≤ 2 * truncationRadius k
  · rw [weightMultiplier_eq β k x (fun j => (h j).trans (le_add_of_nonneg_right zero_le_one))]
    simp only [quadWeight, add_mul, Finset.sum_mul, coordWeight_eq k _ x (h _)]
  · simp [hx h]

theorem weight_mass_split (β : ℝ) (k : ℕ) (F : fermionGraph N) :
    weightedMass (cutState F k) (weightMultiplier N β k).value =
      β * ‖fermionGraphValue N (cutState F k)‖ ^ 2 +
        ∑ i, weightedMass (cutState F k) (coordWeight k i) := by
  have h (s : Spins N) := weight_split β k _ (graph_sq_integrable (cutState F k) s)
    ((cut_support F k s).mono fun _ hx h => by simp [(hx h).1])
  unfold weightedMass
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, graph_mass_integral, Finset.sum_comm]

theorem weight_density_split (Z β : ℝ) (k : ℕ) (F : fermionGraph N) :
    weightedFullDensity Z (cutState F k) (weightMultiplier N β k).value =
      β * formEnergy Z (graphFormVector (cutState F k)) +
        ∑ i, weightedFullDensity Z (cutState F k) (coordWeight k i) := by
  have hψ := graphFormVector_sobolev (cutState F k)
  have h (s : Spins N) := weight_split β k _ (hψ.quantumEnergyDensity_integrable Z s)
    ((cut_support F k s).mono fun x hx h => by
      simp [quantumEnergyDensity, graphFormVector_value_eq, graphFormVector_gradient_eq,
        (hx h).1, (hx h).2])
  unfold weightedFullDensity
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← formEnergy_eq_density hψ, Finset.sum_comm]


private def correction (p : FermionMultiplier N) (u : fermionGraph N) (i : Fin N) : ℝ :=
  (∑ s, ∑ a, (⟪graphComponent s (some (i,a)) (p.apply u),
    graphComponent s (some (i,a)) u⟫_ℂ).re) - weightedGradient u p.value i

private theorem correction_sum (p : FermionMultiplier N) (u : fermionGraph N) :
    graphKineticPair (p.apply u) u - weightedKinetic u p.value = ∑ i, correction p u i := by
  unfold graphKineticPair weightedKinetic correction
  rw [Finset.sum_comm, Finset.sum_sub_distrib]

private theorem betaKinetic_pair (β w t : ℝ) (y : Space) (a : Fin 3) (u v : ℂ)
    (ht : t = ‖y‖ ^ 2) :
    betaKinetic β y a u v = β * ‖v‖^2 + t * ‖v‖^2 +
      ((⟪(w : ℂ)*v + ((2*y a : ℝ) : ℂ)*u, v⟫_ℂ).re - w * ‖v‖^2) := by
  rw [ht]
  simp only [betaKinetic, Complex.sq_norm, Complex.normSq_apply, RCLike.inner_apply,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem kinetic_integral (β : ℝ) (k : ℕ) (F : fermionGraph N)
    (s : Spins N) (i : Fin N) (a : Fin 3) :
    let u := cutState F k
    let p := weightMultiplier N β k
    let v := graphComponent s (some (i,a)) u
    (∫ x, betaKinetic β (x i) a (graphComponent s none u x) (v x)) =
      β * (∫ x, ‖v x‖^2) + (∫ x, coordWeight k i x * ‖v x‖^2) +
      ((⟪graphComponent s (some (i,a)) (p.apply u), v⟫_ℂ).re -
        ∫ x, p.value x * ‖v x‖^2) := by
  intro u p v
  have hv : Integrable (fun x => ‖v x‖^2) := (Lp.memLp v).norm.integrable_sq
  have hw := weighted_integrable hv (coordWeight_continuous k i) (coordWeight_bound k i)
  obtain ⟨C, hC⟩ := p.bound
  have hp := weighted_integrable hv p.regular.continuous (C := C)
    (fun x => by simpa only [Real.norm_eq_abs] using hC x)
  have hg := (L2.integrable_inner (𝕜 := ℂ)
    (graphComponent s (some (i,a)) (p.apply u)) v).re
  simp only [RCLike.re_eq_complex_re] at hg
  have hi := integral_add ((hv.const_mul β).add hw) (hg.sub hp)
  simp only [Pi.add_apply, Pi.sub_apply] at hi
  rw [l2_inner_re, ← integral_const_mul, ← integral_add (hv.const_mul β) hw,
    ← integral_sub hg hp, ← hi]
  apply integral_congr_ae
  filter_upwards [cut_support F k s, p.apply_gradient u s i a] with x hx hgx
  by_cases h : ∀ j, ‖x j‖ ≤ 2 * truncationRadius k
  · rw [hgx, show lineDeriv ℝ p.value x (direction i a) = 2 * x i a from
      weightMultiplier_derivative β k x h i a]
    exact betaKinetic_pair β _ _ _ _ _ _ (coordWeight_eq k i x (h i))
  · have hz : v x = 0 := (hx h).2 i a
    simp [hz, betaKinetic]

private theorem qBetaAt_split (Z β : ℝ) (k : ℕ) (F : fermionGraph N) (i : Fin N) :
    let u := cutState F k
    qBetaAt Z β (graphFormVector u) i =
      1/2 * (β * weightedGradient u (fun _ => 1) i +
        weightedGradient u (coordWeight k i) i + correction (weightMultiplier N β k) u i) -
        Z * β * weightedNuclear u i (fun _ => 1) := by
  simp only [qBetaAt, graphFormVector_value_eq, graphFormVector_gradient_eq,
    kinetic_integral β k F, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    weightedGradient, weightedNuclear, correction, one_mul]

private theorem formEnergy_by_coordinate (Z : ℝ) (u : fermionGraph N) :
    formEnergy Z (graphFormVector u) =
      ∑ i, (1/2 * weightedGradient u (fun _ => 1) i -
        Z * weightedNuclear u i (fun _ => 1) + 1/2 * weightedPairs u i (fun _ => 1)) := by
  have hψ := graphFormVector_sobolev u
  have h (s : Spins N) := integral_weighted_quantumDensity hψ Z s (fun _ => 1)
    continuous_const (C := 1) (fun _ => by simp)
  simp only [one_mul, graphFormVector_value_eq, graphFormVector_gradient_eq] at h
  rw [formEnergy_eq_density hψ]
  simp_rw [h]
  unfold weightedGradient weightedNuclear weightedPairs
  simp only [one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· - ·)
    · exact congrArg ((1/2:ℝ) * ·) Finset.sum_comm
    · exact congrArg (Z * ·) Finset.sum_comm
  · exact congrArg ((1/2:ℝ) * ·) Finset.sum_comm


def removalPotential (Z β : ℝ) (x : Configuration N) : ℝ :=
  1/2 * (∑ i, ∑ j, (β + ‖x i‖^2 + ‖x j‖^2) / ‖x i - x j‖) - Z * ∑ i, ‖x i‖

private def cappedPotential (Z β : ℝ) (k : ℕ) (i : Fin N) (x : Configuration N) : ℝ :=
  β/2 * (∑ j, if i ≠ j then 1 / ‖x i - x j‖ else 0) +
    (∑ j, coordWeight k i x * (if i ≠ j then 1 / ‖x i - x j‖ else 0)) -
    Z * (coordWeight k i x / ‖x i‖)

private theorem pair_split (β : ℝ) (x : Configuration N) :
    1/2 * (∑ i, ∑ j, (β + ‖x i‖^2 + ‖x j‖^2) / ‖x i - x j‖) =
      ∑ i, (β/2 * (∑ j, if i ≠ j then 1 / ‖x i - x j‖ else 0) +
        ∑ j, ‖x i‖^2 * (if i ≠ j then 1 / ‖x i - x j‖ else 0)) := by
  let r (i j : Fin N) := if i ≠ j then 1 / ‖x i - x j‖ else 0
  have he (i j : Fin N) : (β + ‖x i‖^2 + ‖x j‖^2) / ‖x i - x j‖ =
      β * r i j + ‖x i‖^2 * r i j + ‖x j‖^2 * r j i := by
    by_cases h : i = j
    · subst j; simp [r]
    · simp only [r, ite_eq_left h, ite_eq_left (Ne.symm h), norm_sub_rev (x j) (x i)]
      ring
  have hswap : (∑ i, ∑ j, ‖x j‖^2 * r j i) = ∑ i, ∑ j, ‖x i‖^2 * r i j := Finset.sum_comm
  simp_rw [he]
  simp only [Finset.sum_add_distrib]
  rw [hswap]
  simp only [← Finset.mul_sum]
  unfold r
  ring

private theorem removalPotential_eq (Z β : ℝ) (k : ℕ) (x : Configuration N)
    (h : ∀ j, ‖x j‖ ≤ 2 * truncationRadius k) :
    removalPotential Z β x = ∑ i, cappedPotential Z β k i x := by
  rw [removalPotential, pair_split, Finset.mul_sum (a := Z), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [cappedPotential, coordWeight_eq k i x (h i), show ‖x i‖ ^ 2 / ‖x i‖ = ‖x i‖ by
    by_cases hr : ‖x i‖ = 0
    · simp [hr]
    · field_simp]

private def geometricTerm (Z β : ℝ) (k : ℕ) (u : fermionGraph N) (i : Fin N) : ℝ :=
  β/2 * weightedPairs u i (fun _ => 1) + weightedPairs u i (coordWeight k i) -
    Z * weightedNuclear u i (coordWeight k i)

private theorem capped_integral (Z β : ℝ) (k : ℕ) (u : fermionGraph N) (i : Fin N) (s : Spins N) :
    let m := fun x => ‖graphComponent s none u x‖^2
    let f := fun (j : Fin N) (x : Configuration N) => if i ≠ j then m x / ‖x i - x j‖ else 0
    Integrable (fun x => cappedPotential Z β k i x * m x) ∧
      (∫ x, cappedPotential Z β k i x * m x) =
        β/2 * (∑ j, ∫ x, f j x) + (∑ j, ∫ x, coordWeight k i x * f j x) -
          Z * ∫ x, coordWeight k i x * (m x / ‖x i‖) := by
  intro m f
  have hf (j : Fin N) : Integrable (f j) := by
    by_cases hij : i ≠ j
    · simpa only [f, m, ite_eq_left hij] using graph_pair_integrable u s i j hij
    · simp only [f, ite_eq_right hij]; exact integrable_zero _ _ _
  have hw (j : Fin N) := weighted_integrable (hf j) (coordWeight_continuous k i) (coordWeight_bound k i)
  have hn := weighted_integrable (graph_nuclear_integrable u s i)
    (coordWeight_continuous k i) (coordWeight_bound k i)
  have ha := integrable_finsetSum Finset.univ fun j _ => hf j
  have hb := integrable_finsetSum Finset.univ fun j _ => hw j
  have he : (fun x => cappedPotential Z β k i x * m x) = fun x =>
      β/2 * (∑ j, f j x) + (∑ j, coordWeight k i x * f j x) -
        Z * (coordWeight k i x * (m x / ‖x i‖)) := by
    funext x
    have hh (j : Fin N) :
        (if i ≠ j then 1 / ‖x i - x j‖ else 0) * m x = f j x := by
      unfold f; split <;> ring
    simp only [cappedPotential, sub_mul, add_mul, mul_assoc, Finset.sum_mul, hh]
    ring
  rw [he]
  refine ⟨(((ha.const_mul _).add hb).sub (hn.const_mul _)), ?_⟩
  have hsub := integral_sub ((ha.const_mul (β/2)).add hb) (hn.const_mul Z)
  simp only [Pi.add_apply] at hsub
  dsimp only [m]
  rw [hsub,
    integral_add (ha.const_mul _) hb, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun j _ => hf j), integral_finsetSum _ (fun j _ => hw j)]

theorem removalPotential_integrable (Z β : ℝ) (k : ℕ) (F : fermionGraph N) (s : Spins N) :
    Integrable (fun x => removalPotential Z β x * ‖graphComponent s none (cutState F k) x‖^2) := by
  apply (integrable_finsetSum Finset.univ fun i _ =>
    (capped_integral Z β k (cutState F k) i s).1).congr
  filter_upwards [cut_support F k s] with x hx
  by_cases h : ∀ j, ‖x j‖ ≤ 2 * truncationRadius k
  · simp only [removalPotential_eq Z β k x h, Finset.sum_mul]
  · simp [(hx h).1]

private theorem geometry_split (Z β : ℝ) (k : ℕ) (F : fermionGraph N) :
    weightedMass (cutState F k) (removalPotential Z β) =
      ∑ i, geometricTerm Z β k (cutState F k) i := by
  let u := cutState F k
  have hs (s : Spins N) : (∫ x, removalPotential Z β x * ‖graphComponent s none u x‖^2) =
      ∑ i, ∫ x, cappedPotential Z β k i x * ‖graphComponent s none u x‖^2 := by
    rw [← integral_finsetSum _ fun i _ => (capped_integral Z β k u i s).1]
    apply integral_congr_ae
    filter_upwards [cut_support F k s] with x hx
    by_cases h : ∀ j, ‖x j‖ ≤ 2 * truncationRadius k
    · simp only [removalPotential_eq Z β k x h, Finset.sum_mul]
    · simp [u, (hx h).1]
  change weightedMass u _ = ∑ i, geometricTerm Z β k u i
  unfold weightedMass
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [(capped_integral Z β k u i _).2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, geometricTerm, weightedPairs, weightedNuclear, one_mul]


private theorem removal_coordinate (Z β : ℝ) (k : ℕ) (F : fermionGraph N) (i : Fin N) :
    let u := cutState F k
    let w := coordWeight k i
    β * (1/2 * weightedGradient u (fun _ => 1) i -
      Z * weightedNuclear u i (fun _ => 1) + 1/2 * weightedPairs u i (fun _ => 1)) +
      weightedFullDensity Z u w + 1/2 * correction (weightMultiplier N β k) u i =
      qBetaAt Z β (graphFormVector u) i + geometricTerm Z β k u i + weightedCoreDensity Z u i w := by
  intro u w
  rw [weightedFullDensity_delete Z u i w (coordWeight_continuous k i) (coordWeight_bound k i)]
  unfold geometricTerm
  rw [qBetaAt_split Z β k F i]
  dsimp only [u, w]
  ring

theorem removal_form_identity (Z β : ℝ) (k : ℕ) (F : fermionGraph N) :
    let u := cutState F k
    (⟪(weightMultiplier N β k).apply u, coulombFormOperator Z N u⟫_ℂ).re =
      qBetaSum Z β u + weightedMass u (removalPotential Z β) +
        ∑ i, weightedCoreDensity Z u i (coordWeight k i) := by
  intro u
  rw [FermionMultiplier.form_weighted_packed, correction_sum, weight_density_split,
    formEnergy_by_coordinate, geometry_split]
  unfold qBetaSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => removal_coordinate Z β k F i

private theorem removal_arithmetic {β U e mass Q V C M A R : ℝ}
    (hb : 0 < β) (he : e ≤ U) (hm : 0 ≤ mass) (hc : e * M ≤ C)
    (ha : A = Q + V + C) (hr : A - e * (β * mass + M) = R) :
    Q + V - β * U * mass ≤ R := by
  linarith only [ha, hr, hc, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hb.le) hm]

theorem weighted_removal {Z β e U : ℝ} {F : fermionGraph (n+1)}
    (hZ : 0 ≤ Z) (hβ : 0 < β) (hF : WeakEigen Z e F) (he : e ≤ energy Z n)
    (hU : e ≤ U) (k : ℕ) :
    let u := cutState F k
    qBetaSum Z β u + weightedMass u (removalPotential Z β) -
      β * U * ‖fermionGraphValue (n+1) u‖^2 ≤ removalConstant β (n+1) * tailMass F k := by
  intro u
  have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ => deleted_core_lower hZ he u k i
  rw [← Finset.mul_sum] at hc
  have hr := weighted_commutator hF k (weightMultiplier (n+1) β k)
  rw [weight_mass_split] at hr
  exact (removal_arithmetic hβ hU (sq_nonneg _) hc (removal_form_identity Z β k F) hr).trans
    (commutatorError_le hβ k F)

def screenedPotential (Z β : ℝ) (S : ℝ → ℝ) (x : Configuration N) : ℝ :=
  removalPotential Z β x - ∑ i, S ‖x i‖

theorem screen_integrable {S : ℝ → ℝ} (hS : Continuous S) {B : ℝ}
    (hB : ∀ r, 0 ≤ r → ‖S r‖ ≤ B) (u : fermionGraph N) (s : Spins N) (i : Fin N) :
    Integrable (fun x => S ‖x i‖ * ‖graphComponent s none u x‖ ^ 2) :=
  weighted_integrable (graph_sq_integrable u s) (hS.comp (continuous_apply i).norm)
    (fun x => hB _ (norm_nonneg (x i)))

theorem screenedPotential_integrable (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S)
    {B : ℝ} (hB : ∀ r, 0 ≤ r → ‖S r‖ ≤ B) (k : ℕ) (F : fermionGraph N) (s : Spins N) :
    Integrable (fun x => screenedPotential Z β S x * ‖graphComponent s none (cutState F k) x‖^2) := by
  simp only [screenedPotential, sub_mul, Finset.sum_mul]
  exact (removalPotential_integrable Z β k F s).sub (integrable_finsetSum _ fun i _ =>
    screen_integrable hS hB (cutState F k) s i)

theorem screened_rearrangement (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S)
    {B : ℝ} (hB : ∀ r, 0 ≤ r → ‖S r‖ ≤ B) (k : ℕ) (F : fermionGraph N) :
    let u := cutState F k
    qBetaScreenedSum Z β S u + weightedMass u (screenedPotential Z β S) =
      qBetaSum Z β u + weightedMass u (removalPotential Z β) := by
  intro u
  have hm (s : Spins N) :
      (∫ x, screenedPotential Z β S x * ‖graphComponent s none u x‖^2) =
        (∫ x, removalPotential Z β x * ‖graphComponent s none u x‖^2) -
          ∑ i, ∫ x, S ‖x i‖ * ‖graphComponent s none u x‖^2 := by
    simp only [screenedPotential, sub_mul, Finset.sum_mul]
    rw [integral_sub (removalPotential_integrable Z β k F s)
      (integrable_finsetSum _ fun i _ => screen_integrable hS hB u s i),
      integral_finsetSum _ fun i _ => screen_integrable hS hB u s i]
  simp only [weightedMass, hm, Finset.sum_sub_distrib, qBetaScreenedSum, qBetaScreenedAt,
    graphFormVector_value_eq, Finset.sum_add_distrib, qBetaSum]
  rw [Finset.sum_comm (f := fun i s => ∫ x, S ‖x i‖ * ‖graphComponent s none u x‖ ^ 2)]
  ring

theorem screened_weighted_removal {Z β e U : ℝ} {F : fermionGraph (n+1)}
    (hZ : 0 ≤ Z) (hβ : 0 < β) (hF : WeakEigen Z e F) (he : e ≤ energy Z n)
    (hU : e ≤ U) {S : ℝ → ℝ} (hS : Continuous S) {B : ℝ}
    (hB : ∀ r, 0 ≤ r → ‖S r‖ ≤ B) (k : ℕ) :
    let u := cutState F k
    qBetaScreenedSum Z β S u + weightedMass u (screenedPotential Z β S) -
      β * U * ‖fermionGraphValue (n+1) u‖^2 ≤ removalConstant β (n+1) * tailMass F k := by
  dsimp only
  rw [screened_rearrangement Z β hS hB k F]
  exact weighted_removal hZ hβ hF he hU k

end
end W4Ionization.Unconditional
