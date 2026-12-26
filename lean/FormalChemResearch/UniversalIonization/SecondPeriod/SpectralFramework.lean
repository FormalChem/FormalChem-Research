module

public import FormalChemResearch.UniversalIonization.SecondPeriod.HomogeneousFamily
public import FormalChemResearch.UniversalIonization.SecondPeriod.SlaterTrials
public import FormalChemResearch.UniversalIonization.SecondPeriod.GeneralRiccati
public import FormalChemResearch.UniversalIonization.SecondPeriod.FluorineExteriorBridge
public import Mathlib.Data.ENat.Basic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.SecondPeriod

open GeneralRiccati HomogeneousFamily SlaterTrials

noncomputable section

/-- Pauli lower bound from scalar radial thresholds. The occupation deficits
    below the common floor are counted twice for s states and six times
    for p states. The d and higher channels start at the common floor. -/
def occupationLower (N : ℕ) (floor : ℝ) (s p : List ℚ) : ℝ :=
  N*floor + 2*(s.map (fun τ => (τ:ℝ)-floor)).sum +
    6*(p.map (fun τ => (τ:ℝ)-floor)).sum

def ChannelBounds (index : ℝ → ℕ → ℝ → ENat) (beta floor : ℚ) (ell : ℕ)
    (levels : List ℚ) : Prop :=
  (∀ entry ∈ levels.zipIdx, index beta ell entry.1 ≤ (entry.2 : ENat)) ∧
  index beta ell floor ≤ (levels.length : ENat) ∧ levels.IsChain (· < ·) ∧
  (∀ τ ∈ levels, τ < floor)

def OccupationBounds (index : ℝ → ℕ → ℝ → ENat) (beta floor : ℚ)
    (s p : List ℚ) : Prop :=
  ChannelBounds index beta floor 0 s ∧ ChannelBounds index beta floor 1 p ∧
  ∀ ell : ℕ, 2 ≤ ell → index beta ell floor = 0

/-- Analytic hypotheses for spin-1/2 fermions in the nonrelativistic Coulomb
    Hamiltonian at charge Z, with energies measured in Hartree units. -/
structure AtomicSpectralModelZ (Z : ℕ) where
  /-- Infimum of the N-electron Coulomb Hamiltonian spectrum. -/
  E : ℕ → ℝ
  /-- Existence of a nonzero L² eigenstate at energy at most E(N-1). -/
  HasEigenLeThreshold : ℕ → Prop
  /-- Spin-excluded index of the weighted radial form at threshold τ.
      Its potential is ℓ(ℓ+1)/(2r²) - Zβ/(r(β+r²)) - τ/(β+r²)
      - r²/(2(β+r²)²). The index may be infinite. -/
  radialNegIndex : ℝ → ℕ → ℝ → ENat
  /-- Exterior Dirichlet N-fermion energy of the one-body potential
      -Z/r + (t u - u²/2)/s with u = s/(r+s), on r > b. -/
  screenedExteriorEnergy : ℕ → ℝ → ℝ → ℝ → ℝ

  /-- Standard HVZ monotonicity. -/
  hvz_mono : ∀ N : ℕ, 2 ≤ N → E N ≤ E (N-1)

  /-- Standard variational principle with the Slater–Condon expectation. -/
  rayleigh_ritz_1s2_2s2_2p :
    ∀ (trial : Trial), 5 ≤ Z → Z ≤ 10 →
      0 < trial.s1 → 0 < trial.s2 → 0 < trial.p → E Z ≤ trial.energy Z

  /-- Standard centrifugal comparison by the min-max principle. -/
  radial_index_mono_ell :
    ∀ (beta τ : ℝ) (ell₀ ell : ℕ), ell₀ ≤ ell →
      radialNegIndex beta ell τ ≤ radialNegIndex beta ell₀ τ

  /-- Standard scalar ground-state transform with Dirichlet cuts followed by
      the min-max principle. A validated supersolution permits one negative
      direction per cut. -/
  riccati_supersolution :
    ∀ {beta : ℚ} (cert : RiccatiCert Z beta), RiccatiCertValid cert →
      radialNegIndex beta cert.ell cert.tau ≤ (cert.cuts.length : ENat)

  /-- Composite analytic input. Zero-box quadratic-weight removal with
      the spin-1/2 Pauli variational occupation estimate. -/
  quadratic_removal_constant_screen :
    ∀ (N : ℕ) (beta U floor : ℚ) (s p : List ℚ) (g : ℝ),
      2 ≤ N → 0 < beta → E (N-1) ≤ U →
      OccupationBounds radialNegIndex beta floor s p →
      (∀ x : Fin N → Space, (∀ i j, i ≠ j → x i ≠ x j) →
        (N:ℝ)*g ≤ weightedRepulsion beta x - Z*radiusSum x) →
      0 < occupationLower N floor s p+(N:ℝ)*g-(beta:ℝ)*U →
      E N = E (N-1) ∧ ¬ HasEigenLeThreshold N

  /-- Composite analytic input. One empty-core moment with the least radius
      constrained by the exterior Dirichlet gap, and Pauli occupation in
      the ordinary weighted channels. -/
  quadratic_removal_empty_core_moment :
    ∀ (N : ℕ) (beta U floor : ℚ) (s p : List ℚ) (b d lam t scale G : ℝ),
      (hN : 2 ≤ N) → 0 < beta → E (N-1) ≤ U →
      0 < b → 0 < d → 0 ≤ lam → 0 < scale → 1/2 ≤ t →
      d ≤ screenedExteriorEnergy N b t scale - t^2/(2*scale) - U →
      OccupationBounds radialNegIndex beta floor s p →
      (∀ x : Fin N → Space, (∀ i j, i ≠ j → x i ≠ x j) → (∀ j, ‖x ⟨0, by omega⟩‖ ≤ ‖x j‖) →
        G ≤ weightedRepulsion beta x - Z*radiusSum x +
          lam*(d*(max 0 (‖x ⟨0, by omega⟩‖-b))^2-1/2)) →
      0 < occupationLower N floor s p + G - (beta:ℝ)*U →
      E N = E (N-1) ∧ ¬ HasEigenLeThreshold N

  /-- Pauli comparison for the screened exterior Dirichlet energy at Z = 9.
      The 13 distinct spin-counted orbitals use the radial form
      `FluorineExterior.radialEnergy`. The kernel proves the numerical bound
      in `FluorineExterior.certified_fluorine_exterior_sum_ge`. -/
  fluorine_exterior_pauli :
    Z = 9 → ∃ (levels : FluorineExterior.RadialLevels) (pick : Fin 13 → FluorineExterior.Orbital),
      Function.Injective pick ∧
      ∑ i, levels.energy (pick i).ell (pick i).radial ≤ screenedExteriorEnergy 13 (7/50) 5 (14/25)

theorem fluorine_exterior_lower {Z : ℕ} (M : AtomicSpectralModelZ Z) (hZ : Z = 9) :
    (-11427/200 : ℝ) ≤ M.screenedExteriorEnergy 13 (7/50) 5 (14/25) := by
  obtain ⟨levels, pick, hpick, hsum⟩ := M.fluorine_exterior_pauli hZ
  exact (FluorineExterior.certified_fluorine_exterior_sum_ge levels pick hpick).trans hsum

theorem energy_le_neutral {Z : ℕ} (M : AtomicSpectralModelZ Z) (hZ : 1 ≤ Z)
    (N : ℕ) (hN : Z ≤ N) : M.E N ≤ M.E Z := by
  induction N, hN using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (M.hvz_mono (n+1) (by omega)).trans ih

theorem certified_radial_index {Z : ℕ} (M : AtomicSpectralModelZ Z)
    {beta : ℚ} {cert : RiccatiCert Z beta} (h : RiccatiCertValid cert) :
    M.radialNegIndex beta cert.ell cert.tau ≤ (cert.cuts.length : ENat) :=
  M.riccati_supersolution cert h

theorem radial_tail_of_certificate {Z : ℕ} (M : AtomicSpectralModelZ Z)
    {beta : ℚ} {cert : RiccatiCert Z beta} (h : RiccatiCertValid cert)
    (hcut : cert.cuts = []) (ell : ℕ) (hell : cert.ell ≤ ell) :
    M.radialNegIndex beta ell cert.tau = 0 := by
  apply nonpos_iff_eq_zero.mp
  have hIndex := M.riccati_supersolution cert h
  rw [hcut] at hIndex
  exact (M.radial_index_mono_ell _ _ _ _ hell).trans hIndex

end
end AtomicIonization.SecondPeriod
