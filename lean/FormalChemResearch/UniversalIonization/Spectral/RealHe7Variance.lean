module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7SpatialGap
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ContractCost
public import FormalChemResearch.UniversalIonization.Spectral.RealHeProjectedMoments

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

/-- The centred radial variance of a ground spatial singlet, written as
`r⁴ - (3/2) r² + 9/16`, is the integral of `(‖p.1‖² - 3/4)²` against `|φ|²`. -/
theorem centered_radial_eq (φ : Wave) (h : Good φ) :
    (∫ p : P, (‖p.1‖^2 - 3/4)^2 * ‖φ p.1 p.2‖^2) =
      heOneElectronR4 φ - 3/2 * heOneElectronR2 φ + 9/16 := by
  have hg : IsHeGroundSpatialSinglet φ := h.1
  have hmass := hg.mass
  have hi2 := hg.radius_integrable
  have hi4 := hg.radius_fourth_integrable
  have hi0 : Integrable (fun p : P => ‖φ p.1 p.2‖^2) := hg.mem.norm.integrable_sq
  have hfun : (fun p : P => (‖p.1‖^2 - 3/4)^2 * ‖φ p.1 p.2‖^2)
      = fun p : P => (‖p.1‖^4 * ‖φ p.1 p.2‖^2 - (3/2) * (‖p.1‖^2 * ‖φ p.1 p.2‖^2))
        + (9/16) * ‖φ p.1 p.2‖^2 := by
    funext p
    ring
  have hA : Integrable (fun p : P => ‖p.1‖^4 * ‖φ p.1 p.2‖^2
      - (3/2) * (‖p.1‖^2 * ‖φ p.1 p.2‖^2)) := hi4.sub (hi2.const_mul (3/2))
  have hG : Integrable (fun p : P => (9/16) * ‖φ p.1 p.2‖^2) := hi0.const_mul (9/16)
  have e1 : (∫ p : P, (‖p.1‖^4 * ‖φ p.1 p.2‖^2 - (3/2) * (‖p.1‖^2 * ‖φ p.1 p.2‖^2))
        + (9/16) * ‖φ p.1 p.2‖^2)
      = (∫ p : P, ‖p.1‖^4 * ‖φ p.1 p.2‖^2 - (3/2) * (‖p.1‖^2 * ‖φ p.1 p.2‖^2))
        + ∫ p : P, (9/16) * ‖φ p.1 p.2‖^2 :=
    integral_add hA hG
  have e2a : (∫ p : P, ‖p.1‖^4 * ‖φ p.1 p.2‖^2 - (3/2) * (‖p.1‖^2 * ‖φ p.1 p.2‖^2))
      = (∫ p : P, ‖p.1‖^4 * ‖φ p.1 p.2‖^2)
        - ∫ p : P, (3/2) * (‖p.1‖^2 * ‖φ p.1 p.2‖^2) :=
    integral_sub hi4 (hi2.const_mul (3/2))
  have e2b : (∫ p : P, (3/2) * (‖p.1‖^2 * ‖φ p.1 p.2‖^2))
      = (3/2) * ∫ p : P, (‖p.1‖^2 * ‖φ p.1 p.2‖^2) :=
    integral_const_mul (3/2) _
  have e3 : (∫ p : P, (9/16) * ‖φ p.1 p.2‖^2) = (9/16) * ∫ p : P, ‖φ p.1 p.2‖^2 :=
    integral_const_mul (9/16) _
  rw [hfun, e1, e2a, e2b, e3, hmass, mul_one]
  unfold heOneElectronR4 heOneElectronR2
  ring

/-- The centred second radial moment of a ground spatial singlet is bounded by
`1577/400`.  The spatial gap gives `heR2Variance ≤ 2 m / (5/7)` and the
projected moment bound gives `m < 13/10`; the quadratic
`m^2 + (13/10) m - 338/100` factors as `(m - 13/10)(m + 26/10)`, so the
extremal value sits at `m = 13/10`. -/
theorem centered_variance (φ : Wave) (h : Good φ) :
    (∫ p : P, (‖p.1‖^2 - 3/4)^2 * ‖φ p.1 p.2‖^2) ≤ 1577/400 := by
  rw [centered_radial_eq φ h]
  have hvar : heR2Variance φ ≤ 2 * heOneElectronR2 φ / (5/7) :=
    h.1.variance_bound (by norm_num) h.1.gap_five_sevenths
  have hm0 : 0 ≤ heOneElectronR2 φ := integral_nonneg fun p => by positivity
  have hm13 : heOneElectronR2 φ < 13/10 := h.2.2.2
  unfold heR2Variance at hvar
  nlinarith only [hvar, hm0, hm13]

/-- The centred radial variance in the form consumed by the reflected
channel estimate. -/
theorem radial_variance_le (φ : Wave) (h : Good φ) :
    heOneElectronR4 φ - 3/2 * heOneElectronR2 φ + 9/16 ≤ 1577/400 := by
  rw [← centered_radial_eq φ h]
  exact centered_variance φ h

end
end AtomicIonization.Unconditional
