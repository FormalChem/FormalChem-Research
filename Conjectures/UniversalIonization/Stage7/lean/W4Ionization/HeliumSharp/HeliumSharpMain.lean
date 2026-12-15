import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumDianion.He4Main
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumDianion.HeliumTrial
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumSharp.He2Polarizability
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumSharp.He3Weight

namespace W4Ionization.HeliumSharp
open W4Ionization.HeliumDianion

/-- The checked scalar witnesses supplied to the continuum reduction. -/
structure LiangScalarInputs : Prop where
  ode : ∀ r : ℝ, 0 < r → deriv (deriv radialMode) r + radialWeight 1 r * radialMode r = 0
  log_convex : ∀ r : ℝ, 0 < r → 0 < deriv (deriv radialLog) r
  moment_signs : 0 < exponentialMoment 2 ∧ exponentialMoment (15/7) < 0
  weight : ∀ r b : ℝ, 0 < r → 1 ≤ b → b ≤ 15/14 → (25/6)*radialPotential r < radialWeight b r
  angular : ∀ r : ℝ, 0 < r →
    r^2*(radialPotential r + 1/(20*(Real.sqrt (r^2+2))^3)) ≤ (5/21)*(9/4)
  angular_le_radial : (5/21 : ℝ) < 6/25
  trace : ∀ t : ℝ, t ≤ 1/16 → 1+((2/3)/(2-2/3))*t ≤ 33/32
  gradient : (1-4*(6/25)*(33/32):ℝ)/2 = 1/200
  eta : 1/200 < etaShift-heTrialEnergy
  scalar_seven : ∀ y : ℝ, 0 ≤ y → y ≤ 1/4 →
    13/10+(7/2)*(41/500)+3/4-10/3 +
      Real.sqrt (3/2)*(Real.sqrt (27/32)+Real.sqrt ((3/2)*(2*(13/10)/(5/7)+(13/10-3/4)^2)))*y +
      ((3/4-10/3)/2)*y^2 < -(45/1000)

theorem liang_scalar_inputs : LiangScalarInputs where
  ode := radial_ode_residual
  log_convex := radial_log_convex
  moment_signs := exponential_moment_signs
  weight := full_radius_weight_enclosure
  angular := nonradial_weight_bound
  angular_le_radial := independent_nonradial_bound.2
  trace := trace_bound
  gradient := gradient_coefficient
  eta := eta_coefficient_lower.2.2
  scalar_seven := section_seven_scalar

/-- Abstract spectral interface at Z=2. The base model supplies the four-electron
    estimates. Hydrogenic energy and the variational interpretation are spectral inputs.
    The state type ranges over normalized three-electron form-domain vectors, with spin
    reduction as in Liang, arXiv:2611.19370v2, Lemma 3.1. -/
structure HeliumSharpSpectralModel extends HeliumSpectralModel where
  hydrogenic : E 1 = -2
  State : Type
  form : State → ℝ
  gradSquared : State → ℝ
  etaSquared : State → ℝ
  /-- From Proposition 4.1 and L² rigidity: vanishing gradient and remainder force zero state. -/
  normalized_nonzero : ∀ ψ, 0 < gradSquared ψ + etaSquared ψ
  /-- Propositions 4.1 and 5.1, (6.14), §§7–8 including the constrained radial
      lemma and Appendix A. This field is the continuum form estimate for the decomposition. -/
  liang_coercivity : LiangScalarInputs → ∀ ψ,
    E 2 + (gradSquared ψ + etaSquared ψ)/200 ≤ form ψ
  three_variational : IsGLB (Set.range form) (E 3)
  threshold_eigenstate : HasEigenLeThreshold 3 → ∃ ψ, form ψ ≤ E 2
  /-- Dirichlet restriction to configurations with every electron in the open ball. -/
  inBall : ℝ → Set State
  ballEnergy : ℝ → ℝ
  ball_variational : ∀ R : ℝ, 0 < R → IsGLB (form '' inBall R) (ballEnergy R)
  /-- CAR localization of the creation operator and the one-particle Hardy estimate. -/
  localized_norm : ∀ R : ℝ, 0 < R → ∀ ψ ∈ inBall R,
    1 ≤ (1+4*R^2)*(gradSquared ψ+etaSquared ψ)

/-- An explicit abstract model with a continuum of energies above its unattained
    three-electron threshold and attained finite-ball minima. -/
theorem HeliumSharpSpectralModel.nonempty_witness : Nonempty HeliumSharpSpectralModel := by
  let bottom : ℝ := -7259/2500
  let energy := fun n : ℕ => if 2 ≤ n then bottom else if n = 1 then -2 else 0
  let form := fun s : Set.Ioi (0:ℝ) => bottom + s.val/200
  refine ⟨{
    E := energy
    HasEigenLeThreshold := fun n => n = 1 ∨ n = 2
    radialNegIndex := fun _ _ => 0
    exteriorEnergy := fun _ => 0
    hvz_mono := ?_
    eigen_of_lt_threshold := ?_
    rayleigh_ritz_helium := ?_
    empty_core_exterior := by norm_num
    radial_index_mono_ell := fun _ _ _ => le_rfl
    riccati_supersolution := fun _ _ => zero_le
    weighted_eigen_occupation := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by omega
    lieb_maximal_charge := fun _ h => by omega
    hydrogenic := by norm_num [energy,bottom]
    State := Set.Ioi (0:ℝ)
    form := form
    gradSquared := fun ψ => ψ.val
    etaSquared := fun _ => 0
    normalized_nonzero := fun ψ => by rw [add_zero]; exact ψ.property
    liang_coercivity := fun _ ψ => by simp [energy,form]
    three_variational := ?_
    threshold_eigenstate := fun h => by omega
    inBall := fun R => {ψ : Set.Ioi (0:ℝ) | 1 ≤ (1+4*R^2)*ψ.val}
    ballEnergy := fun R => bottom+1/(200*(1+4*R^2))
    ball_variational := ?_
    localized_norm := fun _ _ _ h => by rw [add_zero]; exact h
  }⟩
  · intro n hn
    by_cases h : n = 2
    · subst n; norm_num [energy,bottom]
    · simp [energy,hn,show 2 ≤ n-1 by omega]
  · intro n hn h
    by_contra hc
    have h' : 2 ≤ n-1 := by omega
    simp [energy,hn,h'] at h
  · rw [he_trial_energy_exact]
    norm_num [energy,bottom]
  · change IsGLB (Set.range form) bottom
    constructor
    · rintro _ ⟨s,rfl⟩
      dsimp [form]
      exact le_add_of_nonneg_right (div_nonneg (le_of_lt (show 0 < s.val from s.property)) (by norm_num))
    · intro l hl
      by_contra! hc
      let s : Set.Ioi (0:ℝ) := ⟨100*(l-bottom), by change 0 < 100*(l-bottom); linarith⟩
      have hh := hl (Set.mem_range_self s)
      change l ≤ bottom+100*(l-bottom)/200 at hh
      rw [show bottom+100*(l-bottom)/200 = (l+bottom)/2 by ring] at hh
      have h2 := (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).1 hh
      apply hc.not_ge
      calc
        l = l*2-l := by ring
        _ ≤ l+bottom-l := sub_le_sub_right h2 l
        _ = bottom := by ring
  · intro R _
    have hp : 0 < 1+4*R^2 := by positivity
    constructor
    · rintro _ ⟨s,hs,rfl⟩
      exact dirichlet_ball_coercivity (E := bottom) (g := s.val) (e := 0) (by simp [form])
        (by rw [add_zero]; exact hs)
    · intro l hl
      let s : Set.Ioi (0:ℝ) := ⟨1/(1+4*R^2), one_div_pos.mpr hp⟩
      have hs : 1 ≤ (1+4*R^2)*s.val := by dsimp [s]; field_simp; exact le_rfl
      have hh := hl (Set.mem_image_of_mem form (show s ∈ {ψ | 1 ≤ (1+4*R^2)*ψ.val} from hs))
      dsimp [s,form] at hh
      rw [mul_comm 200, div_mul_eq_div_div]
      exact hh

theorem helium_neutral_binds (M : HeliumSharpSpectralModel) : M.E 2 < M.E 1 := by
  rw [M.hydrogenic]
  exact (M.rayleigh_ritz_helium.trans he_trial_energy_lt).trans_lt (by norm_num)

theorem helium_nonbinding_three (M : HeliumSharpSpectralModel) :
    M.E 3 = M.E 2 ∧ ¬ M.HasEigenLeThreshold 3 := by
  have h (ψ : M.State) : M.E 2 < M.form ψ := by
    linarith only [M.liang_coercivity liang_scalar_inputs ψ, M.normalized_nonzero ψ]
  refine ⟨le_antisymm (M.hvz_mono 3 (by decide)) (M.three_variational.2 ?_), ?_⟩
  · rintro _ ⟨ψ,rfl⟩
    exact (h ψ).le
  · intro he
    obtain ⟨ψ,hψ⟩ := M.threshold_eigenstate he
    exact (h ψ).not_ge hψ

theorem helium_dirichlet_ball_gap (M : HeliumSharpSpectralModel) (R : ℝ) (hR : 0 < R) :
    M.E 2 + 1/(200*(1+4*R^2)) ≤ M.ballEnergy R := by
  apply (M.ball_variational R hR).2
  rintro _ ⟨ψ,hψ,rfl⟩
  exact dirichlet_ball_coercivity (M.liang_coercivity liang_scalar_inputs ψ) (M.localized_norm R hR ψ hψ)

theorem helium_exact_Nc_eq_two (M : HeliumSharpSpectralModel) :
    M.E 2 < M.E 1 ∧ ∀ N : ℕ, 3 ≤ N →
      M.E N = M.E (N-1) ∧ ¬ M.HasEigenLeThreshold N := by
  refine ⟨helium_neutral_binds M, fun N hN => ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN
  · exact helium_nonbinding_three M
  · exact he_ionization_bound_le_three M.toHeliumSpectralModel N hN

end W4Ionization.HeliumSharp
