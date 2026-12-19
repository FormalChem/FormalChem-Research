import Conjectures.PerdewSunFx.N2.RadialN2Bound
import Chemlib.QuantumChemistry.SpinHalf
import Chemlib.QuantumChemistry.SlaterDeterminant
import Chemlib.QuantumChemistry.VariationalPrinciple

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace PerdewSunFx.ChemlibBridge

open Chemlib.QuantumChemistry
open scoped ComplexConjugate

variable (φ : SlaterOrbitals 2)

/-- Conjugation makes the Pauli Y component use Im(φ₀ * conj φ₁), as in N2. -/
def localSpinor (x : Point3) (i : Fin 2) : ℂ :=
  conj (φ.orbital i x) / (Real.sqrt (density φ x) : ℂ)

private theorem normSq_localSpinor (x : Point3) (i : Fin 2) :
    Complex.normSq (localSpinor φ x i) = ‖φ.orbital i x‖ ^ 2 / density φ x := by
  rw [localSpinor, Complex.normSq_div, Complex.normSq_conj, Complex.normSq_ofReal,
    Real.mul_self_sqrt (density_nonneg φ x), Complex.normSq_eq_norm_sq]

theorem localSpinor_isPureState {x : Point3} (hx : 0 < density φ x) :
    SpinHalf.IsPureState (localSpinor φ x) := by
  simp only [SpinHalf.IsPureState, normSq_localSpinor, ← Finset.sum_div]
  exact div_self hx.ne'

private theorem pauli_components (ψ : Fin 2 → ℂ) :
    SpinHalf.blochVector ψ =
      ![2 * (conj (ψ 0) * ψ 1).re, 2 * (conj (ψ 0) * ψ 1).im,
        Complex.normSq (ψ 0) - Complex.normSq (ψ 1)] := by
  funext i
  fin_cases i
  · norm_num [SpinHalf.blochVector, SpinHalf.spinExpectation, Fin.sum_univ_two,
      SpinHalf.pauli, SpinHalf.sigma1, Complex.mul_re]
    ring
  · norm_num [SpinHalf.blochVector, SpinHalf.spinExpectation, Fin.sum_univ_two,
      SpinHalf.pauli, SpinHalf.sigma2, Complex.mul_re, Complex.mul_im]
    ring
  · exact SpinHalf.blochVector_third_eq_population_difference

theorem blochVector_eq_spinHalf (x : Point3) :
    N2.blochVector φ x = SpinHalf.blochVector (localSpinor φ x) := by
  have h := density_nonneg φ x
  have cross : conj (localSpinor φ x 0) * localSpinor φ x 1 =
      φ.orbital 0 x * conj (φ.orbital 1 x) / (density φ x : ℂ) := by
    simp [localSpinor, div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt h]
  rw [pauli_components, cross]
  funext i
  change ![2 * (φ.orbital 0 x * conj (φ.orbital 1 x)).re,
    2 * (φ.orbital 0 x * conj (φ.orbital 1 x)).im,
    ‖φ.orbital 0 x‖ ^ 2 - ‖φ.orbital 1 x‖ ^ 2] i / density φ x = _
  fin_cases i <;> simp [normSq_localSpinor, ← mul_div_assoc, sub_div]

theorem overlap_normSq_eq_exchangeKernel (x y : Point3) :
    Complex.normSq (SpinHalf.overlap (localSpinor φ y) (localSpinor φ x)) =
      exchangeKernel φ x y / (density φ x * density φ y) := by
  have hov : SpinHalf.overlap (localSpinor φ y) (localSpinor φ x) =
      rdm1 φ x y / ((Real.sqrt (density φ x) : ℂ) * Real.sqrt (density φ y)) := by
    simp [SpinHalf.overlap, localSpinor, rdm1, div_mul_div_comm, ← Finset.sum_div, mul_comm]
  rw [hov, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
    Real.mul_self_sqrt (density_nonneg φ x), Real.mul_self_sqrt (density_nonneg φ y),
    Complex.normSq_eq_norm_sq, exchangeKernel]

theorem exchangeKernel_eq_bloch_of_spinHalf (x y : Point3) :
    exchangeKernel φ x y = 1 / 2 * density φ x * density φ y *
      (1 + SpinHalf.dot (N2.blochVector φ x) (N2.blochVector φ y)) := by
  rcases (mul_nonneg (density_nonneg φ x) (density_nonneg φ y)).eq_or_lt with h | h
  · have hz := le_antisymm ((exchangeKernel_le_mul_density φ x y).trans h.ge)
      (exchangeKernel_nonneg φ x y)
    rw [hz, mul_assoc (1 / 2 : ℝ), ← h, mul_zero, zero_mul]
  have hx := pos_of_mul_pos_left h (density_nonneg φ y)
  have hy := pos_of_mul_pos_right h (density_nonneg φ x)
  rw [blochVector_eq_spinHalf, blochVector_eq_spinHalf,
    ← SpinHalf.overlap_normSq_eq_bloch _ _ (localSpinor_isPureState φ hx)
      (localSpinor_isPureState φ hy), overlap_normSq_eq_exchangeKernel, exchangeKernel_symm φ y x]
  field_simp

/-- Evaluating a coefficient vector against this probe gives the orbital value at x. -/
def evalProbe (x : Point3) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i => conj (φ.orbital i x)

open SlaterDeterminant in
theorem amplitude_norm_sq_eq_pairDensity (x y : Point3) :
    ‖amplitude ℂ ![evalProbe φ x, evalProbe φ y] (EuclideanSpace.basisFun (Fin 2) ℂ)‖ ^ 2 =
      density φ x * density φ y - exchangeKernel φ x y := by
  simp [amplitude, Matrix.det_fin_two, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, evalProbe, density, exchangeKernel, rdm1,
    Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

open SlaterDeterminant in
theorem mixed_amplitude_norm_sq_eq_pairDensity (x y : Point3) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖amplitude ℂ ![evalProbe φ x, evalProbe φ y]
      (mixOrbitals (EuclideanSpace.basisFun (Fin 2) ℂ) U)‖ ^ 2 =
      density φ x * density φ y - exchangeKernel φ x y := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  obtain ⟨phase, hdet⟩ := unitary_phase b b hU
  have hvec : occupationVector b (slater ℂ (mixOrbitals b U)) =
      U.det • occupationVector b (slater ℂ b) := by
    rw [phase]
    ext i : 1
    simp [occupationVector]
  rw [← overlap_eq_det b, hvec, inner_smul_right, overlap_eq_det, norm_mul,
    hdet, one_mul, amplitude_norm_sq_eq_pairDensity]

open VariationalPrinciple

theorem galerkin_rayleigh_bounds {n : ℕ} [Nonempty (Fin n)] (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.IsHermitian) (c : EuclideanSpace ℂ (Fin n)) (hc : c ≠ 0) :
    groundEnergy M hM ≤ rayleigh M c ∧ rayleigh M c ≤ -groundEnergy (-M) hM.neg := by
  refine ⟨rayleigh_ge_groundEnergy M hM c hc, ?_⟩
  have h := rayleigh_ge_groundEnergy (-M) hM.neg c hc
  simpa [rayleigh, hermOp, inner_neg_right, neg_div] using neg_le_neg h

variable {N n : ℕ} (ψ : SlaterOrbitals N) (x : Fin n → Point3)

def exchangeGram : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (exchangeKernel ψ (x i) (x j) : ℂ)

theorem exchangeGram_isHermitian : (exchangeGram ψ x).IsHermitian := by
  ext i j
  simp [exchangeGram, exchangeKernel_symm ψ (x j) (x i)]

theorem exchangeGram_spectral_bound [Nonempty (Fin n)] (c : EuclideanSpace ℂ (Fin n)) :
    (∑ t, ‖∑ i, c i * transition ψ t (x i)‖ ^ 2) ≤
      -groundEnergy (-(exchangeGram ψ x)) (exchangeGram_isHermitian ψ x).neg * ‖c‖ ^ 2 := by
  by_cases hc : c = 0
  · simp [hc]
  have h := (galerkin_rayleigh_bounds _ (exchangeGram_isHermitian ψ x) c hc).2
  rw [rayleigh, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hc))] at h
  have form : inner ℂ c (hermOp (exchangeGram ψ x) c) =
      ((∑ t, ‖∑ i, c i * transition ψ t (x i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← exchangeKernel_quadratic_form ψ x (fun i => c i)]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, hermOp, Matrix.toEuclideanLin,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, exchangeGram,
      Matrix.of_apply, Pi.star_apply, Complex.star_def, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rwa [form, Complex.ofReal_re] at h

end PerdewSunFx.ChemlibBridge
