module

public import Chemlib.QuantumChemistry.SlaterDeterminant
public import Chemlib.QuantumChemistry.SpinHalf
public import Chemlib.QuantumChemistry.VariationalPrinciple
public import FormalChem.QuantumChemistry.CoordinateScaling.Dilation
public import FormalChem.QuantumChemistry.ThomasFermi.Energy
public import FormalChem.QuantumChemistry.VirialTheorem
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace FormalChemResearch.MullerQ2Atomic
open Chemlib.QuantumChemistry FormalChem.QuantumChemistry
open CoordinateScaling VirialTheorem

theorem neon_spin_count : 5 * Module.finrank ℂ (Fin 2 → ℂ) = 10 := by
  rw [SpinHalf.spin_state_dimension]

theorem opposite_spin :
    SpinHalf.IsPureState ![1, 0] ∧ SpinHalf.IsPureState ![0, 1] ∧
    SpinHalf.overlap ![1, 0] ![0, 1] = 0 := by
  simp [SpinHalf.IsPureState, SpinHalf.overlap, Fin.sum_univ_two]

theorem core_antisymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x v : Fin 10 → E) {i j : Fin 10} (h : i ≠ j) :
    SlaterDeterminant.amplitude ℂ (x ∘ Equiv.swap i j) v =
    -SlaterDeterminant.amplitude ℂ x v :=
  SlaterDeterminant.electron_exchange x v h

theorem core_kinetic {T V : ℝ} (h : HasDerivAt (scaledEnergy (-1) T V) 0 1)
    (e : T + V = -1) : 2 * T = 2 := by
  linarith [(coulomb_identities h).2.1]

/-- Per-spin density. The two spin blocks give four Hartree and two exchange terms. -/
def interaction (ρ : Space → ℝ) (v : Fin 5 → Space → ℂ) :=
  4 * hartree ρ + 2 * fockExchange v

theorem interaction_kernel (ρ : Space → ℝ) (v : Fin 5 → Space → ℂ) :
    interaction ρ v = 4 * hartree ρ -
      coulombPair (fun x y => ‖exchangeKernel v x y‖ ^ 2) := by
  unfold interaction fockExchange
  ring

theorem core_dilation {a : ℝ} (ha : 0 < a) (Z : ℝ) (ρ : Space → ℝ)
    (v : Fin 5 → Space → ℂ) :
    interaction (scale a ρ) (fun i => scaleOrbital a (v i)) +
        2 * nuclear Z (scale a ρ) =
      a * (interaction ρ v + 2 * nuclear Z ρ) := by
  have hp := ThomasFermi.potential_scale ha Z ρ
  rw [ThomasFermi.potential, ThomasFermi.potential, hartree_scale ha] at hp
  unfold interaction
  rw [hartree_scale ha, fockExchange_scale ha]
  linarith

/-- An infimum carries a lower-bound rule even when no minimizer exists. -/
structure Spectrum where
  State : Type
  energy : State → ℝ
  bottom : ℝ
  glb : IsGLB (Set.range energy) bottom

theorem Spectrum.trial (s : Spectrum) (x : s.State) : s.bottom ≤ s.energy x :=
  s.glb.1 ⟨x, rfl⟩

theorem Spectrum.lower (s : Spectrum) {b : ℝ} (h : ∀ x, b ≤ s.energy x) : b ≤ s.bottom :=
  s.glb.2 (by rintro _ ⟨x, rfl⟩; exact h x)

end FormalChemResearch.MullerQ2Atomic
