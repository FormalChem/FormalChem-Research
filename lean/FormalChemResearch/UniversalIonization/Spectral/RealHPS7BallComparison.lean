module

public import FormalChemResearch.UniversalIonization.Spectral.RealHPS7BallPotential
public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearSmear
public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearGaussian

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.HPS7Virial
open Universal MeasureTheory Screening SublinearCoulomb OAI.CoulombAtom
noncomputable section
set_option maxHeartbeats 1500000

variable {N : ℕ} {d R : ℝ}

/-- The two antipodal translates have cancelling linear terms. -/
theorem sphere_second (x : Position) (d : ℝ) :
    (∫ y, ‖y‖^2 ∂hpsSphere x d) = ‖x‖^2 + d^2 := by
  let U : Position ≃ₗᵢ[ℝ] Position := LinearIsometryEquiv.neg ℝ
  let f (y : Position) := ‖x + d • y‖^2
  have hc : Continuous f := by unfold f; fun_prop
  have hi : Integrable f sphereLaw := by
    have h := hpsSphere_integrable (f := fun y => ‖y‖^2) (by fun_prop) x d
    rwa [hpsSphere,integrable_map_measure (by fun_prop) (by fun_prop)] at h
  have hi' : Integrable (fun y => f (U y)) sphereLaw := by
    exact (integrable_map_measure hc.aestronglyMeasurable
      U.continuous.measurable.aemeasurable).mp (by rw [sphereLaw_isometry]; exact hi)
  have he : (∫ y, f (U y) ∂sphereLaw) = ∫ y, f y ∂sphereLaw := by
    rw [← integral_map U.continuous.measurable.aemeasurable hc.aestronglyMeasurable,
      sphereLaw_isometry]
  have hp : ∀ᵐ y ∂sphereLaw, f y + f (U y) = 2*(‖x‖^2 + d^2) := by
    filter_upwards [sphereLaw_unit] with y hy
    change ‖x + d • y‖^2 + ‖x + d • (-y)‖^2 = _
    rw [smul_neg,← sub_eq_add_neg,parallelogram_law_with_norm ℝ,
      norm_smul,hy,mul_one,Real.norm_eq_abs,sq_abs]
  have h := integral_congr_ae hp
  rw [integral_add hi hi',he,integral_const] at h
  simp only [probReal_univ,one_smul] at h
  rw [hpsSphere,integral_map (by fun_prop) (by fun_prop)]
  change (∫ y, f y ∂sphereLaw) = _
  linarith only [h]

private theorem sphere_tangent (hN : 0 < N) (hR : 0 < R) (x : Position) (d : ℝ) :
    3*N/(2*R)-N/(2*R^3)*(‖x‖^2+d^2) ≤ ∫ y, potential (ball N R) y ∂hpsSphere x d := by
  have hi := hpsSphere_integrable (f := fun y => ‖y‖^2) (by fun_prop) x d
  have h := integral_mono ((integrable_const _).sub (hi.const_mul _))
    (potential_integrable (ball_bound hN hR)) (ball_tangent hN hR)
  simp only [Pi.sub_apply,integral_sub (integrable_const _) (hi.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,sphere_second] at h
  exact h

def pairWeight (x : Configuration N) : ℝ :=
  ∑ i, ∑ j, if i < j then 1 / ‖x i - x j‖ else 0

private theorem pair_half (x : Configuration N) :
    pairWeight x = (∑ i, ∑ j, 1/‖x i-x j‖)/2 := by
  have he (i j : Fin N) : (if i ≠ j then 1/‖x i-x j‖ else 0) = 1/‖x i-x j‖ := by
    by_cases hij : i = j <;> simp [hij]
  rw [pairWeight, sum_pairs_half (fun i j => 1/‖x i-x j‖) (fun i j => by rw [norm_sub_rev])]
  simp only [he]
  ring

/-- Compare the smeared points with a diffuse ball. The signed Coulomb
positivity in smear_comparison includes both diagonal self-energy costs. -/
theorem comparison (hN : 0 < N) (hR : 0 < R) (hd : 0 < d)
    {x : Configuration N} (hx : Function.Injective x) :
    N * (3*N/(2*R)) - N/(2*R^3)*(hpsMoment 2 x + N*d^2) -
      3*(N : ℝ)^2/(5*R) - N/(2*d) ≤ pairWeight x := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => sphere_tangent hN hR (x i) d
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hc := smear_comparison (ball_bound hN hR) hx hd
  rw [ball_self hN hR] at hc
  rw [pair_half]
  simp only [hpsMoment, Real.rpow_two]
  exact (sub_le_sub (sub_le_sub hs le_rfl) le_rfl).trans hc

private theorem pair_constant (a : ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, if i < j then a else 0) = N * ((N : ℝ) - 1) / 2 * a := by
  have h (i j : Fin N) : (if i ≠ j then a else 0) = a - (if i = j then a else 0) := by
    by_cases hij : i = j <;> simp [hij]
  rw [sum_pairs_half (fun _ _ => a) (fun _ _ => rfl)]
  simp only [h, Finset.sum_sub_distrib]
  simp
  ring

private theorem pair_tangent {d : ℝ} (hd : 0 < d) :
    ∀ᵐ x : Configuration N,
      (N : ℝ) * ((N : ℝ) - 1) / 2 * (3 / (2 * d)) -
        (N / (2 * d ^ 3)) * hpsMoment 2 x ≤ pairWeight x := by
  have hne : ∀ᵐ x : Configuration N, ∀ i j, i ≠ j → x i ≠ x j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (configuration_pair_ne i j)
  filter_upwards [hne] with x hx
  calc
    _ ≤ (∑ i : Fin N, ∑ j : Fin N, if i < j then 3 / (2 * d) else 0) -
        (∑ i, ∑ j, if i < j then ‖x i - x j‖ ^ 2 else 0) / (2 * d ^ 3) := by
      rw [pair_constant]
      exact sub_le_sub_left ((div_le_div_of_nonneg_right (hps_pair_distance_sq_le x)
        (by positivity : (0 : ℝ) ≤ 2 * d ^ 3)).trans_eq (by ring)) _
    _ ≤ pairWeight x := by
      simp only [pairWeight, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i < j
      · simp only [ite_eq_left hij]
        exact inv_ge_cubic_tangent (norm_pos_iff.mpr (sub_ne_zero.mpr (hx i j hij.ne))) hd
      · simp [hij]

/-- Two choices for the repulsion per particle times the rms radius.
The second argument gives the particle count, the third its cube root. -/
def q (useBall : Bool) (n x : ℝ) : ℝ :=
  if useBall then ballC*n - ballE*x else 707/2000*n - 21/40

private theorem ball_arithmetic {x L : ℝ} (hx : 0 < x) (hL : 0 < L)
    (hn : x^3 = (N : ℝ)) :
    let R := 129/100 * L
    let d := L/x
    N * (3*N/(2*R)) - N/(2*R^3)*(N*d^2) -
      3*(N : ℝ)^2/(5*R) - N/(2*d) - N/(2*R^3)*(N*L^2) =
      q true N x * N / L := by
  simp only [q,ite_true,ballC,ballE,← hn]
  field_simp
  ring

theorem repulsion_tangent (useBall : Bool) (hN : 0 < N)
    {u L : ℝ} (hu : 0 < u) (hu3 : u^3 = (N : ℝ)) (hL : 0 < L) :
    ∃ a b : ℝ, 0 ≤ b ∧ a - b*(N*L^2) = q useBall N u * N / L ∧
      ∀ᵐ x : Configuration N, a - b*hpsMoment 2 x ≤ pairWeight x := by
  cases useBall
  · let d := 10/7*L
    have hd : 0 < d := by unfold d; positivity
    refine ⟨_,_,?_,?_,pair_tangent hd⟩
    · positivity
    · simp only [q, Bool.false_eq_true, ite_false, d]
      field_simp
      ring
  · let R := 129/100*L
    let d := L/u
    have hR : 0 < R := by unfold R; positivity
    have hd : 0 < d := by unfold d; positivity
    refine ⟨_,_,?_,ball_arithmetic hu hL hu3,?_⟩
    · positivity
    filter_upwards [configuration_ae_nonsingular N] with x hx
    refine le_trans (le_of_eq ?_) (comparison hN hR hd hx.2)
    unfold d R
    ring

end
end AtomicIonization.Unconditional.HPS7Virial
