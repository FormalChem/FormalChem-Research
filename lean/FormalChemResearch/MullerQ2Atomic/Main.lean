module

public import FormalChemResearch.MullerQ2Atomic.Angular
public import FormalChemResearch.MullerQ2Atomic.Hydrogen
public import FormalChemResearch.MullerQ2Atomic.Shell
public import FormalChemResearch.MullerQ2Atomic.Thresholds
public import FormalChemResearch.MullerQ2Atomic.Witness

@[expose] public section
noncomputable section
namespace FormalChemResearch.MullerQ2Atomic
open FormalChem.QuantumChemistry VirialTheorem CoordinateScaling

/-- Identify the reference polynomial from the scaled spatial orbitals.
The radial Slater–Condon integrals and stationarity are analytic inputs. -/
theorem neon_core_energy {Z T : ℝ} (hz : 0 < Z) (ρ : Space → ℝ)
    (v : Fin 5 → Space → ℂ) (mass : (∫ x, ρ x) = 5)
    (stationary : HasDerivAt (scaledEnergy (-1) T (nuclear 1 ρ)) 0 1)
    (levelSum : T + nuclear 1 ρ = -1) (slater : interaction ρ v = shellEnergy 1 1) :
    2 * (∫ x, scale Z ρ x) = 10 ∧
    2 * Z^2*T + 2*Z*nuclear 1 (scale Z ρ) +
      interaction (scale Z ρ) (fun i => scaleOrbital Z (v i)) = common Z := by
  constructor
  · rw [scale_mass hz, mass]
    norm_num
  · have h := core_dilation hz 1 ρ v
    rw [nuclear_scale hz, slater, neon_first_order] at h
    have t := core_kinetic stationary levelSum
    have v₁ : nuclear 1 ρ = -2 := by linarith
    rw [nuclear_scale hz, v₁, show T = 1 by linarith]
    unfold common
    rw [v₁] at h
    linarith

theorem rational_gap :
    let g : ℚ := (15.9059859242807194556875964707061147412986909069621506891 -
      15.8930174164427832766110690767692735475956005423983075203)/2
    (g : ℝ) = certified ∧ 6050037002 ≤ g*933035176847 ∧
      g*933035176846 < 6050037002 := by
  norm_num [certified]

theorem neon_eventually (family : ∀ n : ℕ, 933035176847 ≤ n → NeonContinuumModel n)
    (regions : ∀ n h, Regions (family n h).modes)
    (trial : ∀ n h, Hylleraas (family n h).trialData) :
    ∀ n (h : 933035176847 ≤ n),
      0.00648425391896808 < (family n h).density.bottom - (family n h).exactStates.bottom :=
  fun n h => certified_positive.trans_le
    (muller_q2_neon_continuum_disproof_nat n h (family n h) (regions n h) (trial n h)).1

end FormalChemResearch.MullerQ2Atomic
