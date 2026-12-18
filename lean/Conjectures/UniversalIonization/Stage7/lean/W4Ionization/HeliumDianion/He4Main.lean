import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumDianion.He4TreeData
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumDianion.He4RiccatiData
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumDianion.HeliumTrial
import Mathlib.Data.ENat.Basic

namespace W4Ionization.HeliumDianion

/-- Spectral inputs for the spin-1/2 fermionic Coulomb atom with Z = 2.
    The weighted eigenfunction inequality is the analytic removal and
    occupation step. The arithmetic and geometric bounds it consumes are
    established independently by the certificates in this namespace. -/
structure HeliumSpectralModel where
  /-- Bottom of the fermionic Coulomb Hamiltonian spectrum at electron count N. -/
  E : ℕ → ℝ
  /-- There is a nonzero square-integrable eigenfunction with energy ≤ E(N-1). -/
  HasEigenLeThreshold : ℕ → Prop
  /-- Negative index of the scalar radial form, excluding spin multiplicity.
      The threshold enters as (he4Screen(r) - τ)/(4 + r²). Other terms are
      -8/(r(4 + r²)), -r²/(2(4 + r²)²), and ℓ(ℓ+1)/(2r²). -/
  radialNegIndex : ℕ → ℝ → ENat
  /-- Infimum of the four-electron form with Dirichlet restriction to
      configurations with all four radii above b. -/
  exteriorEnergy : ℝ → ℝ
  /-- HVZ monotonicity of the ionization threshold. -/
  hvz_mono : ∀ N : ℕ, 2 ≤ N → E N ≤ E (N - 1)
  /-- Spectrum strictly below the HVZ threshold is discrete. -/
  eigen_of_lt_threshold : ∀ N : ℕ, 2 ≤ N → E N < E (N - 1) → HasEigenLeThreshold N
  /-- Rayleigh–Ritz with the two-electron spin singlet Hylleraas trial state. -/
  rayleigh_ritz_helium : E 2 ≤ heTrialEnergy
  /-- Exterior localization estimate for the empty-core region, j = 1. -/
  empty_core_exterior : -(39629 / 29600 : ℝ) ≤ exteriorEnergy (37/20)
  /-- Centrifugal monotonicity of the scalar negative index. -/
  radial_index_mono_ell : ∀ (ell : ℕ) (tau : ℝ),
    1 ≤ ell → radialNegIndex ell tau ≤ radialNegIndex 1 tau
  /-- Barta–Sturm comparison on the intervals between the interior cuts. -/
  riccati_supersolution : ∀ cert : RiccatiCert, RiccatiCertValid cert →
    radialNegIndex cert.ell (cert.tau : ℝ) ≤ (cert.cuts.length : ENat)
  /-- Weighted removal with β = 4 and j = 1, followed by fermionic
      occupation of the scalar radial levels with spin multiplicity two. -/
  weighted_eigen_occupation :
    ∀ (U G tau0 tau1 tauP : ℝ),
      E 3 ≤ U → U + 39/25 ≤ exteriorEnergy (37/20) →
      tau0 < tau1 → tau1 ≤ tauP →
      (∀ x : He4Config, Function.Injective x → G ≤ he4GeomPotential x) →
      radialNegIndex 0 tau0 = 0 → radialNegIndex 0 tau1 ≤ (1 : ENat) →
      (∀ ell : ℕ, 1 ≤ ell → radialNegIndex ell tauP = 0) →
      HasEigenLeThreshold 4 → 2*tau0 + 2*tau1 + G ≤ 4*U
  /-- Lieb's bound N < 2Z + 1 for a bound Coulombic atom, at Z = 2. -/
  lieb_maximal_charge : ∀ N : ℕ, HasEigenLeThreshold N → N ≤ 4

theorem he4_margin_pos :
    (2 * (-21/2 : ℝ) + 2 * (-771/100) + 25) - 4 * (-2903/1000) = 24 / 125 := by
  norm_num

theorem he4_empty_core_gap (M : HeliumSpectralModel) :
    -(2903/1000 : ℝ) + 39/25 ≤ M.exteriorEnergy (37/20) :=
  (show -(2903/1000 : ℝ) + 39/25 ≤ -(39629/29600 : ℝ) by norm_num).trans
    M.empty_core_exterior

private theorem equality_of_no_eigen (M : HeliumSpectralModel) (N : ℕ) (hN : 2 ≤ N)
    (h : ¬ M.HasEigenLeThreshold N) : M.E N = M.E (N - 1) :=
  le_antisymm (M.hvz_mono N hN)
    (le_of_not_gt fun hlt => h (M.eigen_of_lt_threshold N hN hlt))

theorem he_nonbinding_four (M : HeliumSpectralModel) :
    M.E 4 = M.E 3 ∧ ¬ M.HasEigenLeThreshold 4 := by
  have hU : M.E 3 ≤ -(2903/1000 : ℝ) :=
    (M.hvz_mono 3 (by decide)).trans (M.rayleigh_ritz_helium.trans he_trial_energy_lt)
  have hS0 : M.radialNegIndex 0 (-21/2) = 0 := by
    apply nonpos_iff_eq_zero.mp
    have h := M.riccati_supersolution he4S0 he4S0_valid
    change M.radialNegIndex 0 ((-21/2 : ℚ) : ℝ) ≤ 0 at h
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using h
  have hS1 : M.radialNegIndex 0 (-771/100) ≤ (1 : ENat) := by
    have h := M.riccati_supersolution he4S1 he4S1_valid
    change M.radialNegIndex 0 ((-771/100 : ℚ) : ℝ) ≤ 1 at h
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using h
  have hP0 : M.radialNegIndex 1 (-69/10) ≤ 0 := by
    have h := M.riccati_supersolution he4P0 he4P0_valid
    change M.radialNegIndex 1 ((-69/10 : ℚ) : ℝ) ≤ 0 at h
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using h
  have hP (ell : ℕ) (hell : 1 ≤ ell) : M.radialNegIndex ell (-69/10) = 0 :=
    nonpos_iff_eq_zero.mp ((M.radial_index_mono_ell ell _ hell).trans hP0)
  have hn : ¬ M.HasEigenLeThreshold 4 := by
    intro h
    have hb := M.weighted_eigen_occupation _ 25 (-21/2) (-771/100) (-69/10)
      hU (he4_empty_core_gap M) (by norm_num) (by norm_num) he4_geometry_ge_25 hS0 hS1 hP h
    linarith only [hb, he4_margin_pos]
  exact ⟨equality_of_no_eigen M 4 (by decide) hn, hn⟩

theorem he_ionization_bound_le_three (M : HeliumSpectralModel) :
    ∀ N : ℕ, 4 ≤ N → M.E N = M.E (N - 1) ∧ ¬ M.HasEigenLeThreshold N := by
  intro N hN
  rcases eq_or_lt_of_le hN with rfl | hN
  · exact he_nonbinding_four M
  · have hn : ¬ M.HasEigenLeThreshold N :=
      fun h => (not_le_of_gt hN) (M.lieb_maximal_charge N h)
    exact ⟨equality_of_no_eigen M N (by omega) hn, hn⟩

end W4Ionization.HeliumDianion
