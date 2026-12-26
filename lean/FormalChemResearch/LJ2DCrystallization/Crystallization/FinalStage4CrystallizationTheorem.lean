module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.FinalUnconditionalTheorem
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJStage4Defs
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJFiniteExcessAndPacking
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJLocalRigidityAndVacancy
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJEmpiricalPalmConvergence

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter LJBochnerKernel LJ2DAnalyticBridgeAndUniqueness LJStage4
open LJMod36PoissonDeriv (aStar)
open scoped Classical Topology

namespace FinalStage4CrystallizationTheorem

alias lj2d_unconditional_exact_crystallization :=
  FinalUnconditionalTheorem.lj2d_unconditional_exact_crystallization

alias lj2d_unconditional_periodic_global_uniqueness :=
  FinalUnconditionalTheorem.lj2d_unconditional_periodic_global_uniqueness

noncomputable def strictCertificate : StrictCertificate :=
  Classical.choice <| by
    obtain ⟨z, hs, hint, hpos, hinv, hm, hstrict, hgap⟩ :=
      FinalUnconditionalTheorem.lj2d_unconditional_strict_certificate
    exact ⟨⟨z, hs, hint, hpos, hinv, hm, hstrict, hgap⟩⟩

/-- Theorem 4.1. The energy excess controls the number of ordered off-shell pairs. -/
theorem lj2d_unconditional_pair_excess_concentration {R₀ δ : ℝ} (hR₀ : 0 < R₀) (hδ : 0 < δ) :
    ∃ c > 0, ∀ {N : ℕ} (X : Fin N → Point2), Function.Injective X → 1 ≤ N →
      ((badPairs X R₀ δ).card : ℝ) ≤
        (2 * (N : ℝ) / c) * (ljEnergy X / (N : ℝ) - e_tri Z_A2_6 Z_A2_12) :=
  pair_excess_concentration_of_cert strictCertificate hR₀ hδ

section OptimalSequence

variable (X : ∀ N : ℕ, Fin N → Point2) (hInj : ∀ N, Function.Injective (X N))
  (hLim : Tendsto (fun N => ljEnergy (X N) / (N : ℝ)) atTop (𝓝 (e_tri Z_A2_6 Z_A2_12)))

include hInj hLim

/-- The off-shell pair count per particle vanishes along every asymptotically optimal sequence. -/
theorem lj2d_unconditional_pair_excess_tendsto_zero {R₀ δ : ℝ} (hR₀ : 0 < R₀) (hδ : 0 < δ) :
    Tendsto (fun N => ((badPairs (X N) R₀ δ).card : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
  pair_excess_tendsto_zero_of_cert strictCertificate X hInj hLim hR₀ hδ

/-- Theorem 4.2(a). Away from shell radii the exact closed balls match. -/
theorem lj2d_unconditional_local_crystallization_nonshell
    (R : ℝ) (hR : 0 < R) (hns : ∀ p : ℤ × ℤ, ‖a2Pt p‖ ≠ R) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => (((Finset.univ : Finset (Fin N)).filter
      (fun i => HasNonShellBijection (X N) R ε i)).card : ℝ) / (N : ℝ)) atTop (𝓝 1) :=
  local_crystallization_nonshell_of_clean_family X
    (cleanEnergyFamily_of_cert strictCertificate X hInj hLim) R hR hns ε hε

/-- Theorem 4.2(b). Allowing a collar gives a matching at every positive radius. -/
theorem lj2d_unconditional_local_crystallization_collar
    (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) (hε' : ε < aStar / 4) :
    Tendsto (fun N => (((Finset.univ : Finset (Fin N)).filter
      (fun i => HasCollarBijection (X N) R ε i)).card : ℝ) / (N : ℝ)) atTop (𝓝 1) :=
  local_crystallization_collar_of_clean_family X
    (cleanEnergyFamily_of_cert strictCertificate X hInj hLim) R hR ε hε hε'

variable {m : ℕ} {φ : Fin m → Point2 → ℝ} {F : (Fin m → ℝ) → ℝ}

/-- Theorem 4.3(a). Invariance on the triangular lattice orbit suffices for Palm convergence. -/
theorem lj2d_unconditional_palm_o2_invariant
    (hφ : ∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k))
    (hF : Continuous F) (hbounded : ∃ M, ∀ u, |F u| ≤ M)
    (hInv : ∀ Q : Point2 ≃ₗᵢ[ℝ] Point2,
      F (latticeSum φ Q) = F (latticeSum φ (LinearIsometryEquiv.refl ℝ Point2))) :
    Tendsto (fun N => (∑ i : Fin N,
      F (localSum (X N) φ i (LinearIsometryEquiv.refl ℝ Point2))) / (N : ℝ))
      atTop (𝓝 (F (latticeSum φ (LinearIsometryEquiv.refl ℝ Point2)))) :=
  palm_o2_invariant_of_collar (lj2d_unconditional_local_crystallization_collar X hInj hLim)
    hφ hF hbounded hInv

/-- Theorem 4.3(b). Rotation averaging allows arbitrary bounded continuous observables. -/
theorem lj2d_unconditional_palm_so2_averaged
    (hφ : ∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k))
    (hF : Continuous F) (hbounded : ∃ M, ∀ u, |F u| ≤ M) :
    Tendsto (fun N => (∑ i : Fin N, (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F (localSum (X N) φ i (rot2D θ)))) / (N : ℝ))
      atTop (𝓝 ((2 * Real.pi)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), F (latticeSum φ (rot2D θ))))) :=
  palm_so2_averaged_of_collar (lj2d_unconditional_local_crystallization_collar X hInj hLim)
    hφ hF hbounded

end OptimalSequence

/-- Reflection symmetry identifies the full orthogonal and rotational lattice averages. -/
alias lj2d_lattice_palm_so2_eq_o2 := LJStage4.lattice_palm_so2_eq_o2

end FinalStage4CrystallizationTheorem
