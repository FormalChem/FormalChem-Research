import Conjectures.UniversalIonization.Stage9Unconditional67.Exterior

namespace W4Ionization.Unconditional.Screening.Adaptive
open OAI.CoulombAtom Universal MeasureTheory Filter RealHamiltonian SublinearCoulomb
open private count_nonneg cut_sq_le
  from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearExtBound
open scoped Real
noncomputable section
set_option maxHeartbeats 1300000

variable {N : ℕ} {u z B : ℝ} {x y : Position} {ν : Measure Position} [IsFiniteMeasure ν]

def innerPair (u : ℝ) (x y : Position) := if ‖y‖ ≤ 4*u then ‖x‖ / ‖x-y‖ else 0

theorem shell_pair (hz : 0 < z) (hu : 0 < u) (hx : 4*u < ‖x‖) (hy : y ≠ 0) :
    (∫ w, screen u x w ∂hpsSphere y (shellRadius z y)) ≤ innerPair u x y := by
  have hd := shellRadius_pos hz y
  rw [innerPair]
  split
  next h =>
    have he : 0 < ‖x-y‖ := norm_sub_pos_iff.mpr (by intro he; rw [he] at hx; linarith)
    have hi := (hpsSphere_potential_integrable y x hd).const_mul ‖x‖
    refine (integral_mono_of_nonneg (ae_of_all _ fun w => mul_nonneg (innerCut_range _ _).1
      (by positivity : 0 ≤ ‖x‖ / ‖w-x‖)) hi (ae_of_all _ fun w => ?_)).trans ?_
    · simp only [mul_one_div]
      exact mul_le_of_le_one_left (by positivity) (innerCut_range _ _).2
    rw [integral_const_mul,hpsSphere_newton y x hd,mul_one_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) he (le_max_right _ _)
  next h =>
    have he : ∀ᵐ w ∂hpsSphere y (shellRadius z y), screen u x w = 0 := by
      filter_upwards [shell_support y hd] with w hw
      have hh := norm_le_norm_add_norm_sub w y
      have hd' : shellRadius z y ≤ ‖y‖/2 := by
        rw [shellRadius,ite_eq_right hy]
        exact min_le_left _ _
      rw [screen,innerCut_zero hu (by linarith : 2*u ≤ ‖w‖),zero_mul]
    exact (integral_eq_zero_of_ae he).le

theorem pair_balance (hu : 0 < u) {X : Configuration N} (hinj : Function.Injective X) :
    exteriorCount u X ^ 2 - exteriorCount u X ≤
      2*(exteriorPairs u X - ∑ i, exteriorCut u (X i)^2 * ∑ j, innerPair u (X i) (X j)) := by
  let w := fun i => exteriorCut u (X i)^2
  let p := fun i j => w i * ‖X i‖ * pairKernel i j X - w i * innerPair u (X i) (X j)
  have hlow (i j) : w i * w j * (‖X i‖/‖X i-X j‖) ≤ p i j := by
    dsimp only [p,pairKernel,innerPair]
    split
    next h =>
      rw [show w j = 0 by simp [w,exterior_zero hu h]]
      exact le_of_eq (by ring)
    next =>
      rw [mul_zero,sub_zero]
      have hh : 0 ≤ w i := sq_nonneg _
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hh (cut_sq_le u (X j)))
        (by positivity : 0 ≤ ‖X i‖/‖X i-X j‖)).trans_eq (by ring)
  have hp (i j : Fin N) : w i*w j - (if i = j then w i else 0) ≤ p i j + p j i := by
    by_cases hij : i = j
    · subst j
      have h : w i*w i ≤ w i := mul_le_of_le_one_right (sq_nonneg _) (cut_sq_le u _)
      simpa [p,innerPair,pairKernel] using sub_nonpos.mpr h
    have ht : 1 ≤ ‖X i‖/‖X i-X j‖ + ‖X j‖/‖X i-X j‖ := by
      rw [← add_div,one_le_div (norm_sub_pos_iff.mpr (hinj.ne hij))]
      exact norm_sub_le _ _
    have hh := hlow j i
    rw [norm_sub_rev (X j) (X i),mul_comm (w j)] at hh
    rw [ite_eq_right hij,sub_zero]
    refine (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ht).trans ?_
    rw [mul_add]
    exact add_le_add (hlow i j) hh
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hp i j
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,← Finset.mul_sum,← Finset.sum_mul] at hs
  rw [Finset.sum_comm (f := fun i j => p j i),← two_mul,← sq] at hs
  have he : (∑ i, ∑ j, p i j) =
      exteriorPairs u X - ∑ i, w i * ∑ j, innerPair u (X i) (X j) := by
    simp only [p,Finset.sum_sub_distrib,Finset.mul_sum,exteriorPairs,w]
  rw [he] at hs
  exact hs

-- The exact gradient bound needed by the Stage 8 constant is kept
-- explicit. Stage 7's own norm estimate only gives 96 π u.
theorem screening (hz : 0 < z) (hu : 0 < u) (hν : BoundedPotential ν B)
    (hfield : ∀ x : Position, 4*u < ‖x‖ →
      (∫ y, ‖fderiv ℝ (screen u x) y‖^2) ≤ 32/3*Real.pi*u)
    (htail : ∀ x : Position, 4*u < ‖x‖ →
      z - 4*sommerfeld/u^3 ≤ ∫ y, screen u x y ∂ν)
    {X : Configuration N} (h0 : ∀ i, X i ≠ 0) (hinj : Function.Injective X) :
    exteriorCount u X * (z - 4*sommerfeld/u^3 - √(16/3)*√u*√(D (cloud z X) ν)) +
      (exteriorCount u X ^ 2 - exteriorCount u X)/2 ≤ exteriorPairs u X := by
  let L := z - 4*sommerfeld/u^3 - √(16/3)*√u*√(D (cloud z X) ν)
  have hp (x : Position) (hx : 4*u < ‖x‖) : L ≤ ∑ j, innerPair u x (X j) := by
    have hf := (cloud_bound hz X).finite hν
    have hd := signed_positive hf
    have hl := screen_lipschitz hu hx.le
    have hg := coulomb_dual hf (screen_compact hu x) hl
    have hk : √(D (cloud z X) ν/(2*Real.pi)) * √(∫ y, ‖fderiv ℝ (screen u x) y‖^2) ≤
        √(16/3)*√u*√(D (cloud z X) ν) := by
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hfield x hx)) (by positivity)).trans_eq ?_
      rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
      ring
    have hi j := hl.continuous.integrable_of_hasCompactSupport
      (μ := hpsSphere (X j) (shellRadius z (X j))) (screen_compact hu x)
    rw [cloud,integral_finsetSum_measure (fun j _ => hi j)] at hg
    have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => shell_pair hz hu hx (h0 j)
    unfold L
    unfold cloud at hk ⊢
    linarith only [(abs_le.mp hg).1,htail x hx,hk,hs]
  have hs : exteriorCount u X * L ≤ ∑ i, exteriorCut u (X i)^2 * ∑ j, innerPair u (X i) (X j) := by
    rw [exteriorCount,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases le_or_gt ‖X i‖ (4*u) with hi|hi
    · simp [exterior_zero hu hi]
    exact mul_le_mul_of_nonneg_left (hp _ hi) (sq_nonneg _)
  unfold L at hs
  linarith only [hs,pair_balance hu hinj]

end
end W4Ionization.Unconditional.Screening.Adaptive
