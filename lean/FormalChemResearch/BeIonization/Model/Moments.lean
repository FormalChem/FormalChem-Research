module

public import FormalChem.QuantumChemistry.CoordinateScaling.Dilation
public import FormalChem.QuantumChemistry.VirialTheorem
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace BeIonization.Moments

open MeasureTheory Set
open FormalChem.QuantumChemistry

noncomputable section

def exponential (n : ℕ) (a : ℝ) : ℝ := n.factorial / a ^ (n + 1)

theorem exponential_integral (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ r : ℝ in Ioi 0, r ^ n * Real.exp (-(a * r)) = exponential n a := by
  have h := VirialTheorem.radial_moment n (ζ := a / 2) (by positivity)
  simpa only [exponential, show 2 * (a / 2) = a by ring] using h

theorem density_scale_mass {a : ℝ} (ha : 0 < a) (rho : VirialTheorem.Space → ℝ) :
    (∫ x, CoordinateScaling.scale a rho x) = ∫ x, rho x :=
  CoordinateScaling.scale_mass ha rho

end
end BeIonization.Moments
