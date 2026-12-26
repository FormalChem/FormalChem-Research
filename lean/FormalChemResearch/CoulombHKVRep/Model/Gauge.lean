module

public import FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.HohenbergKohn
public import FormalChemResearch.CoulombHKVRep.Certificate.Star
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Gauge constants for the finite lattice Hohenberg–Kohn model

A constant shift of the external potential does not change the ground-state density. The
zero-mean projection removes this gauge freedom: for potentials on a finite lattice, equal
full-support ground densities determine the zero-mean potential uniquely. The gauge reduction
also forces the derivative of any gauge-invariant density map to annihilate constant directions,
and the zero Fourier mode of the star density is its total mass.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FormalChemResearch.CoulombHKVRep.Model.Gauge

open FormalChem.QuantumChemistry.HohenbergKohnAndHuckel

section Lattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The lattice average of a potential. -/
def mean (v : ι → ℝ) : ℝ := (∑ i, v i) / (Fintype.card ι : ℝ)

/-- The zero-mean (gauge-fixed) part of a potential. -/
def zeroMean (v : ι → ℝ) : ι → ℝ := fun i => v i - mean v

omit [DecidableEq ι] in
/-- The zero-mean projection is invariant under constant shifts. -/
theorem zeroMean_gauge [Nonempty ι] (v : ι → ℝ) (c : ℝ) :
    zeroMean (fun i => v i + c) = zeroMean v := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext i
  simp only [zeroMean, mean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hcard]
  ring

omit [DecidableEq ι] in
/-- On a nonempty lattice, a potential has zero mean part zero iff it is constant. -/
theorem zeroMean_eq_zero_iff [Nonempty ι] (v : ι → ℝ) :
    zeroMean v = 0 ↔ ∃ c, v = fun _ => c := by
  constructor
  · intro h
    refine ⟨mean v, funext fun i => ?_⟩
    have := congrFun h i
    simpa [zeroMean] using sub_eq_zero.mp this
  · rintro ⟨c, rfl⟩
    funext i
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [zeroMean, mean, Finset.sum_const, nsmul_eq_mul, hcard]

omit [DecidableEq ι] in
/-- Two potentials differ by a constant iff their zero-mean parts agree. -/
theorem zeroMean_eq_iff [Nonempty ι] (v v' : ι → ℝ) :
    zeroMean v = zeroMean v' ↔ ∃ c, ∀ i, v i - v' i = c := by
  constructor
  · intro h
    refine ⟨mean v - mean v', fun i => ?_⟩
    have hi := congrFun h i
    simp only [zeroMean] at hi
    linarith
  · rintro ⟨c, hc⟩
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hsum : (∑ j, v j) - (∑ j, v' j) = (Fintype.card ι : ℝ) * c := by
      rw [← Finset.sum_sub_distrib]
      calc
        (∑ j, (v j - v' j)) = ∑ _j : ι, c := Finset.sum_congr rfl fun j _ => hc j
        _ = (Fintype.card ι : ℝ) * c := by simp [Finset.sum_const, nsmul_eq_mul]
    funext i
    simp only [zeroMean, mean]
    have hmean : (∑ j, v j) / (Fintype.card ι : ℝ) -
        (∑ j, v' j) / (Fintype.card ι : ℝ) = c := by
      rw [← sub_div, hsum]
      field_simp [hcard]
    linarith [hc i, hmean]

omit [Fintype ι] in
/-- Constant shift of the real lattice Hamiltonian equals adding a scalar multiple of the
identity. -/
theorem hamiltonian_gauge_shift (T : Matrix ι ι ℝ) (v : ι → ℝ) (c : ℝ) :
    hamiltonian T (fun i => v i + c) = hamiltonian T v + c • (1 : Matrix ι ι ℝ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [hamiltonian]
    ring
  · simp [hamiltonian, h]

omit [Fintype ι] in
/-- Constant shift of the complex lattice Hamiltonian. -/
theorem hamiltonian_gauge_shift_complex (T : Matrix ι ι ℂ) (v : ι → ℝ) (c : ℝ) :
    Hermitian.hamiltonian T (fun i => v i + c) =
      Hermitian.hamiltonian T v + (c : ℂ) • (1 : Matrix ι ι ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Hermitian.hamiltonian]
    ring
  · simp [Hermitian.hamiltonian, h]

/-- A constant potential shift adds `c` times the total density to the energy. -/
theorem energy_gauge_shift_complex (T : Matrix ι ι ℂ) (v : ι → ℝ) (c : ℝ) (ψ : ι → ℂ) :
    Hermitian.energy T (fun i => v i + c) ψ =
      Hermitian.energy T v ψ + c * ∑ i, Hermitian.density ψ i := by
  rw [Hermitian.energy_split, Hermitian.energy_split]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A constant potential shift moves a ground state's energy by `c` (unit mass). -/
theorem isGroundState_gauge_shift [Nonempty ι] {T : Matrix ι ι ℂ} {v : ι → ℝ}
    {ψ : ι → ℂ} {E : ℝ} (hψ : Hermitian.IsGroundState T v ψ E) (c : ℝ) :
    Hermitian.IsGroundState T (fun i => v i + c) ψ (E + c) := by
  obtain ⟨hmass, heig, hvar⟩ := hψ
  refine ⟨hmass, ?_, ?_⟩
  · rw [hamiltonian_gauge_shift_complex, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, heig]
    push_cast
    rw [add_smul]
    rfl
  · intro φ hφ
    rw [energy_gauge_shift_complex, hφ, mul_one]
    linarith [hvar φ hφ]

/-- Equal full-support ground densities determine the zero-mean potential uniquely. -/
theorem hk_first_potential_gauge [Nonempty ι] {T : Matrix ι ι ℂ} (hT : T.IsHermitian)
    {v v' : ι → ℝ} {ψ ψ' : ι → ℂ} {E E' : ℝ}
    (hψ : Hermitian.IsGroundState T v ψ E) (hψ' : Hermitian.IsGroundState T v' ψ' E')
    (hρ : ∀ i, Hermitian.density ψ i = Hermitian.density ψ' i)
    (hsupp : ∀ i, ψ' i ≠ 0) :
    zeroMean v = zeroMean v' := by
  have hdiff := Hermitian.hk_first_potential hT hψ hψ' hρ hsupp
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : (∑ j, v j) - (∑ j, v' j) = (Fintype.card ι : ℝ) * (E - E') := by
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ j, (v j - v' j)) = ∑ _j : ι, (E - E') := Finset.sum_congr rfl fun j _ => hdiff j
      _ = (Fintype.card ι : ℝ) * (E - E') := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
  have hmean : (∑ j, v j) / (Fintype.card ι : ℝ) - (∑ j, v' j) / (Fintype.card ι : ℝ) =
      E - E' := by
    rw [← sub_div, hsum]
    field_simp [hcard]
  funext i
  simp only [zeroMean, mean]
  linarith [hdiff i, hmean]

omit [DecidableEq ι] in
/-- The zero-mean part of a potential agrees with the potential modulo a constant. -/
theorem zeroMean_sub_const (v : ι → ℝ) (i : ι) :
    v i - zeroMean v i = mean v := by
  simp [zeroMean]

/-- The zero Fourier mode of the normalized star density equals its total mass `1`. -/
theorem densityFourier_zero_mode :
    FormalChemResearch.CoulombHKVRep.Certificate.Star.densityFourier 0 = 1 :=
  FormalChemResearch.CoulombHKVRep.Certificate.Star.densityFourier_star.1

end Lattice

/-- The derivative of a gauge-invariant density map annihilates every constant direction. -/
theorem gauge_invariant_fderiv_const {ι : Type*} [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : (ι → ℝ) → F) (v : ι → ℝ) (χ : (ι → ℝ) →L[ℝ] F) (hD : HasFDerivAt D χ v)
    (hinv : ∀ (u : ι → ℝ) (c : ℝ), D (fun i => u i + c) = D u) (c : ℝ) :
    χ (fun _ => c) = 0 := by
  let one : ι → ℝ := fun _ => 1
  have hγ : HasDerivAt (fun t : ℝ => v + t • one) one 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const one).const_add v
  have hD0 : HasFDerivAt D χ (v + (0 : ℝ) • one) := by simpa using hD
  have hcomp : HasDerivAt (fun t : ℝ => D (v + t • one)) (χ one) 0 :=
    hD0.comp_hasDerivAt 0 hγ
  have hconst : (fun t : ℝ => D (v + t • one)) = fun _ => D v := by
    funext t
    have : v + t • one = fun i => v i + t := by
      funext i
      simp [one]
    rw [this, hinv v t]
  rw [hconst] at hcomp
  have hzero : χ one = 0 := hcomp.unique (hasDerivAt_const (0 : ℝ) (D v))
  have hscale : (fun _ : ι => c) = c • one := by
    funext i
    simp [one]
  rw [hscale, map_smul, hzero, smul_zero]

end FormalChemResearch.CoulombHKVRep.Model.Gauge
