module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.Inversion
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBochnerKernel
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36AtomicCert
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJ2DAnalyticBridgeAndUniqueness

@[expose] public section




/-!
Modulo 36 Hermite interpolation and radial Fourier pairs.
The polynomial, integral and continuous linear map proofs adapt openai/math,
problem 090 (Apache-2.0), Analysis/Triangular/{Certificate/WaveIntervals,
Schwartz/{TailSpectral,SpectralCLM,InputCLM,FourierCLM,Realness,FourierPair}}.
Here the raw columns are kept separate from the unit Hermite basis.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex Filter Set MeasureTheory LJBochnerKernel LJMod36AtomicCert
open scoped Topology FourierTransform ComplexConjugate

namespace LJMod36Spectral


def hDamp : ℝ := 17 / 50

def HDamp : ℝ := 27 / 50

def kappa : ℝ := Real.pi / 36

def bGeom : ℝ := Real.sqrt 3 / 2

def C0Val : ℝ := 12471189 / 10^6

def finiteNodes : Fin 10 → ℕ := ![1, 3, 4, 7, 9, 12, 13, 16, 19, 21]

def localNodes : Fin 11 → ℕ := ![0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21]
abbrev Node := {n : ℤ // 0 < n ∧ n % 36 ∈ mod36Residues}
abbrev TailNode := {n : Node // n.val ≥ 25}
abbrev TailCoord := TailNode × Fin 2

theorem tail_iff_not_finite (n : Node) :
    n.val ≥ 25 ↔ n.val ∉ Set.range (fun i => (finiteNodes i : ℤ)) := by
  have h₁ : ∀ i, finiteNodes i < 25 := by decide
  constructor
  · rintro h ⟨i, hi⟩
    dsimp only at hi
    have := h₁ i
    omega
  · intro h
    by_contra! hn
    have hn' := n.property.1
    have hr := n.property.2
    rw [Int.emod_eq_of_lt hn'.le (by omega)] at hr
    simp only [mod36Residues, Finset.mem_insert, Finset.mem_singleton] at hr
    apply h
    rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    all_goals first
      | omega
      | exact ⟨0, h.symm⟩ | exact ⟨1, h.symm⟩ | exact ⟨2, h.symm⟩ | exact ⟨3, h.symm⟩
      | exact ⟨4, h.symm⟩ | exact ⟨5, h.symm⟩ | exact ⟨6, h.symm⟩ | exact ⟨7, h.symm⟩
      | exact ⟨8, h.symm⟩ | exact ⟨9, h.symm⟩

/-- Coordinate 0 is the origin. The two entries for finite node i have
indices 2i+1 and 2i+2, in the order of the certificate columns. -/
abbrev FiniteSpace := PiLp 1 (fun _ : Fin 21 => ℝ)
abbrev TailSpace := lp (fun _ : TailCoord => ℝ) 1
abbrev InputCoeff := FiniteSpace × TailSpace

def originCoeff (u : FiniteSpace) : ℝ := u 0

def finiteC_coeff (u : FiniteSpace) (i : Fin 10) : ℝ := u ⟨2*i.val+1, by omega⟩

def finiteD_coeff (u : FiniteSpace) (i : Fin 10) : ℝ := u ⟨2*i.val+2, by omega⟩

def FixedOrigin (a : InputCoeff) : Prop := originCoeff a.1 = C0Val

theorem finiteSpace_norm (u : FiniteSpace) : ‖u‖ = ∑ i, |u i| := by
  simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs]

theorem tailSpace_norm (w : TailSpace) : ‖w‖ = ∑' i, |w i| := by
  simpa using lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal) w

theorem tailSpace_summable (w : TailSpace) : Summable (fun i => |w i|) := by
  simpa using (lp.memℓp w).summable (by simp)

def sineFactor (a : ℤ) (s : ℂ) : ℂ :=
  2 * sin ((kappa : ℂ) * (s - a))

def P_complex (s : ℂ) : ℂ := ∏ a ∈ mod36Residues, sineFactor a s ^ 2

theorem P_complex_ofReal (s : ℝ) : P_complex s = (sineProduct s : ℂ) := by
  simp [P_complex, sineFactor, kappa, sineProduct]

def rawA (a : ℤ) (s : ℂ) : ℂ :=
  4 * (kappa : ℂ)^2 * ∏ r ∈ mod36Residues.erase a, sineFactor r s ^ 2

def rawB (a : ℤ) (s : ℂ) : ℂ :=
  2 * (kappa : ℂ) * sineFactor a s * cos ((kappa : ℂ) * (s - a)) *
    ∏ r ∈ mod36Residues.erase a, sineFactor r s ^ 2

def rawTailD (n : Node) : ℂ → ℂ := dslope P_complex (n.val : ℂ)

def rawTailC (n : Node) : ℂ → ℂ := dslope (rawTailD n) (n.val : ℂ)

theorem differentiable_P : Differentiable ℂ P_complex := by
  unfold P_complex sineFactor
  fun_prop

theorem sineFactor_at_mod (m : ℤ) : sineFactor (m % 36) m = 0 := by
  have h : (m:ℂ) - ((m % 36 : ℤ):ℂ) = 36 * ((m / 36 : ℤ):ℂ) := by
    have hc := congrArg (fun x : ℤ => (x : ℂ)) (Int.emod_add_mul_ediv m 36)
    push_cast at hc
    linear_combination -hc
  unfold sineFactor
  rw [h, Complex.sin_eq_zero_iff.mpr ⟨m / 36, by unfold kappa; push_cast; ring⟩, mul_zero]

theorem double_zero {S : Finset ℤ} {m : ℤ} (hm : m % 36 ∈ S) :
    (∏ a ∈ S, sineFactor a m ^ 2) = 0 ∧
    HasDerivAt (fun z => ∏ a ∈ S, sineFactor a z ^ 2) 0 (m : ℂ) := by
  let f := fun s => ∏ a ∈ S, sineFactor a s
  have hz : f m = 0 := Finset.prod_eq_zero hm (sineFactor_at_mod m)
  have hd : Differentiable ℂ f := by unfold f sineFactor; fun_prop
  simp only [Finset.prod_pow]
  change f m ^ 2 = 0 ∧ HasDerivAt (f ^ 2) 0 (m : ℂ)
  exact ⟨by rw [hz]; norm_num, by simpa [hz] using (hd m).hasDerivAt.pow 2⟩

theorem P_node (n : Node) : P_complex n.val = 0 := (double_zero n.property.2).1

theorem deriv_P_node (n : Node) : deriv P_complex n.val = 0 :=
  (double_zero n.property.2).2.deriv

theorem mod36_card : mod36Residues.card = 15 := by decide

section PolynomialExpansion
open Polynomial

theorem differentiable_rawTailD (n : Node) : Differentiable ℂ (rawTailD n) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (Filter.univ_mem)).mpr
    differentiable_P.differentiableOn

theorem differentiable_rawTailC (n : Node) : Differentiable ℂ (rawTailC n) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (Filter.univ_mem)).mpr
    (differentiable_rawTailD n).differentiableOn

theorem rawTailD_node (n : Node) : rawTailD n n.val = 0 := by
  simp [rawTailD, dslope_same, deriv_P_node]

theorem rawTailD_eq (n : Node) {s : ℂ} (hs : s ≠ (n.val : ℂ)) :
    rawTailD n s = P_complex s / (s-n.val) := by
  simp [rawTailD, dslope_of_ne _ hs, slope_def_field, P_node]

theorem rawTailC_eq (n : Node) {s : ℂ} (hs : s ≠ (n.val : ℂ)) :
    rawTailC n s = P_complex s / (s-n.val)^2 := by
  rw [rawTailC, dslope_of_ne _ hs, slope_def_field, rawTailD_node,
    sub_zero, rawTailD_eq n hs, div_div, pow_two]

def phase (s : ℂ) : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I * s / 18)

def atomFactor (a : ℤ) : Polynomial ℂ :=
  -C (phase (a)) + C 2 * X - C (phase (-a)) * X^2

def atomPolynomial : Polynomial ℂ := ∏ a ∈ mod36Residues, atomFactor a

def cAtomPolynomial (a : ℤ) : Polynomial ℂ :=
  C (4 * (kappa : ℂ)^2) * ∏ r ∈ mod36Residues.erase a, atomFactor r

def dAtomPolynomial (a : ℤ) : Polynomial ℂ :=
  C (Complex.I * (kappa : ℂ)) *
    (C (phase (a)) - C (phase (-a)) * X^2) *
      ∏ r ∈ mod36Residues.erase a, atomFactor r

def fourierCoeff (j : Fin 31) : ℂ := atomPolynomial.coeff j.val

def freq (j : Fin 31) : ℝ := ((j.val : ℝ)-15)/18

def waveDerivative (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : Fin 31, fourierCoeff j * (I*Real.pi*freq j)^k *
    exp (I*Real.pi*freq j*s)

def cShiftPolynomial (a : ℤ) : Polynomial ℂ := X * cAtomPolynomial a

def cCoefficient (a : ℤ) (j : Fin 31) : ℂ := (cShiftPolynomial a).coeff j.val

def dCoefficient (a : ℤ) (j : Fin 31) : ℂ := (dAtomPolynomial a).coeff j.val

theorem phase_add (s t : ℂ) : phase (s+t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  ring


@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
theorem phase_neg_mul (s : ℂ) : phase (-s) * phase s = 1 := by
  rw [← phase_add, neg_add_cancel, phase_zero]

theorem sineFactor_sq (a : ℤ) (s : ℂ) :
    sineFactor a s ^ 2 = 2 - phase ((a : ℂ)-s) -
      phase (s-(a : ℂ)) := by
  let z : ℂ := (kappa : ℂ) * (s-(a : ℂ))
  have hpos : phase (s-(a : ℂ)) = Complex.exp ((2*z)*Complex.I) := by
    unfold phase z kappa
    push_cast
    congr 1
    ring
  have hneg : phase ((a : ℂ)-s) = Complex.exp (-(2*z)*Complex.I) := by
    unfold phase z kappa
    push_cast
    congr 1
    ring
  change (2 * Complex.sin z)^2 = _
  rw [hpos,hneg]
  have hc := Complex.two_cos (2*z)
  rw [Complex.cos_two_mul] at hc
  have hs := Complex.sin_sq_add_cos_sq z
  linear_combination 4*hs - hc

theorem eval_atomFactor (a : ℤ) (s : ℂ) :
    phase (-s) * (atomFactor a).eval (phase s) = sineFactor a s ^ 2 := by
  simp only [atomFactor,eval_sub,eval_add,eval_neg,eval_C,eval_mul,eval_X,eval_pow]
  rw [sineFactor_sq]
  have h1 : phase (-s) * phase (a) = phase ((a : ℂ)-s) := by
    rw [← phase_add]
    congr 1
    ring
  have h2 : phase (-a) * phase s = phase (s-(a : ℂ)) := by
    rw [← phase_add]
    congr 1
    ring
  have h0 := phase_neg_mul s
  linear_combination -h1 - phase (-a) * phase s * h0 - h2 + 2*h0

theorem P_spectral (s : ℂ) :
    P_complex s = phase (-s)^15 * atomPolynomial.eval (phase s) := by
  unfold P_complex atomPolynomial
  simp only [Polynomial.eval_prod]
  calc
    (∏ a ∈ mod36Residues, sineFactor a s ^ 2) =
        ∏ a ∈ mod36Residues, phase (-s) * (atomFactor a).eval (phase s) := by
      apply Finset.prod_congr rfl
      intro a ha
      exact (eval_atomFactor a s).symm
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [mod36_card]

theorem rawA_spectral (a : ℤ) (ha : a ∈ mod36Residues) (s : ℂ) :
    rawA a s = phase (-s)^14 * (cAtomPolynomial a).eval (phase s) := by
  unfold rawA cAtomPolynomial
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hp : (∏ r ∈ mod36Residues.erase a, sineFactor r s ^ 2) =
      phase (-s)^14 * ∏ r ∈ mod36Residues.erase a, (atomFactor r).eval (phase s) := by
    calc
      _ = ∏ r ∈ mod36Residues.erase a, phase (-s) * (atomFactor r).eval (phase s) := by
        apply Finset.prod_congr rfl
        intro r hr
        exact (eval_atomFactor r s).symm
      _ = _ := by rw [Finset.prod_mul_distrib]; simp [Finset.card_erase_of_mem ha, mod36_card]
  rw [hp]
  ring

theorem rawB_factor (a : ℤ) (s : ℂ) :
    2 * (kappa : ℂ) * sineFactor a s *
      Complex.cos ((kappa : ℂ) * (s - (a : ℂ))) =
    Complex.I * (kappa : ℂ) *
      (phase ((a : ℂ)-s)-phase (s-(a : ℂ))) := by
  let z : ℂ := (kappa : ℂ) * (s-(a : ℂ))
  have hpos : phase (s-(a : ℂ)) = Complex.exp ((2*z)*Complex.I) := by
    unfold phase z kappa
    push_cast
    congr 1
    ring
  have hneg : phase ((a : ℂ)-s) = Complex.exp (-(2*z)*Complex.I) := by
    unfold phase z kappa
    push_cast
    congr 1
    ring
  rw [hpos,hneg]
  change 2 * (kappa : ℂ) * (2 * Complex.sin z) * Complex.cos z = _
  have hs := Complex.two_sin (2*z)
  rw [Complex.sin_two_mul] at hs
  linear_combination (kappa : ℂ)*hs

theorem rest_spectral (a : ℤ) (ha : a ∈ mod36Residues) (s : ℂ) :
    (∏ r ∈ mod36Residues.erase a, sineFactor r s ^ 2) =
      phase (-s)^14 * ∏ r ∈ mod36Residues.erase a, (atomFactor r).eval (phase s) := by
  calc
    _ = ∏ r ∈ mod36Residues.erase a, phase (-s) * (atomFactor r).eval (phase s) := by
      apply Finset.prod_congr rfl
      intro r hr
      exact (eval_atomFactor r s).symm
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [Finset.card_erase_of_mem ha, mod36_card]

theorem rawB_spectral (a : ℤ) (ha : a ∈ mod36Residues) (s : ℂ) :
    rawB a s = phase (-s)^15 * (dAtomPolynomial a).eval (phase s) := by
  unfold rawB dAtomPolynomial
  rw [rawB_factor a s, rest_spectral a ha s]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  have hh : phase (-s) *
      (phase (a) - phase (-a) * phase s^2) =
      phase ((a : ℂ)-s) - phase (s-(a : ℂ)) := by
    have h1 : phase (-s) * phase (a) = phase ((a : ℂ)-s) := by
      rw [← phase_add]
      congr 1
      ring
    have h2 : phase (-a) * phase s = phase (s-(a : ℂ)) := by
      rw [← phase_add]
      congr 1
      ring
    have h0 := phase_neg_mul s
    linear_combination h1 - phase (-a) * phase s * h0 - h2
  rw [← hh]
  ring

theorem atomFactor_degree (a : ℤ) : (atomFactor a).natDegree ≤ 2 := by
  unfold atomFactor
  compute_degree!

theorem atomPolynomial_degree : atomPolynomial.natDegree ≤ 30 := by
  unfold atomPolynomial
  apply le_trans (Polynomial.natDegree_prod_le _ _)
  calc
    ∑ a ∈ mod36Residues, (atomFactor a).natDegree ≤ ∑ _a ∈ mod36Residues, 2 :=
      Finset.sum_le_sum (fun a _ => atomFactor_degree a)
    _ = 30 := by norm_num [mod36_card]

lemma phase_nat_mul (n : ℕ) (s : ℂ) : phase s ^ n = phase (n*s) := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

lemma phase_offset (j : Fin 31) (s : ℂ) :
    phase (-s)^15 * phase s^j.val =
      Complex.exp (Complex.I * (Real.pi:ℂ) * (freq j:ℂ) * s) := by
  rw [phase_nat_mul, phase_nat_mul, ← phase_add]
  unfold phase freq
  push_cast
  congr 1
  ring

lemma P_fourier (s : ℂ) : P_complex s = ∑ j : Fin 31,
    fourierCoeff j * Complex.exp (Complex.I * (Real.pi:ℂ) * (freq j:ℂ) * s) := by
  rw [P_spectral, Polynomial.eval_eq_sum_range' (n := 31) (by have := atomPolynomial_degree; omega)]
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change phase (-s)^15 * (fourierCoeff j * phase s^j.val) = _
  rw [mul_left_comm, phase_offset]

lemma waveDerivative_zero : waveDerivative 0 = P_complex := by
  ext s
  simp only [waveDerivative, pow_zero, mul_one, P_fourier]

lemma hasDerivAt_waveDerivative (k : ℕ) (s : ℂ) :
    HasDerivAt (waveDerivative k) (waveDerivative (k+1) s) s := by
  have hh (j : Fin 31) : HasDerivAt
      (fun x : ℂ => fourierCoeff j * (I*Real.pi*freq j)^k * exp (I*Real.pi*freq j*x))
      (fourierCoeff j * (I*Real.pi*freq j)^(k+1) * exp (I*Real.pi*freq j*s)) s := by
    have hj := ((hasDerivAt_id s).const_mul (I*(Real.pi:ℂ)*(freq j:ℂ))).cexp.const_mul
      (fourierCoeff j * (I*Real.pi*freq j)^k)
    simpa only [mul_one, one_mul, pow_succ, mul_assoc, id_eq, mul_comm, mul_left_comm] using hj
  exact HasDerivAt.sum (u := Finset.univ) (fun j _ => hh j)

lemma waveDerivative_eq_iterated (k : ℕ) : waveDerivative k = iteratedDeriv k P_complex := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using waveDerivative_zero
  | succ k hk =>
    rw [iteratedDeriv_succ, ← hk]
    exact funext fun s => (hasDerivAt_waveDerivative k s).deriv.symm

lemma hasDerivAt_P (s : ℂ) : HasDerivAt P_complex (waveDerivative 1 s) s := by
  simpa only [waveDerivative_zero] using hasDerivAt_waveDerivative 0 s

lemma fourier_node_cancel (n : Node) : waveDerivative 0 n.val = 0 := by
  rw [waveDerivative_zero, P_node]

lemma fourier_node_deriv_cancel (n : Node) : waveDerivative 1 n.val = 0 := by
  rw [← (hasDerivAt_P n.val).deriv, deriv_P_node]

def restPolynomial (a : ℤ) : Polynomial ℂ := ∏ r ∈ mod36Residues.erase a, atomFactor r

lemma restPolynomial_degree (a : ℤ) (ha : a ∈ mod36Residues) : (restPolynomial a).natDegree ≤ 28 := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ mod36Residues.erase a, 2 := Finset.sum_le_sum (fun r _ => atomFactor_degree r)
    _ = 28 := by simp [Finset.card_erase_of_mem ha, mod36_card]

lemma cShift_degree (a : ℤ) (ha : a ∈ mod36Residues) : (cShiftPolynomial a).natDegree ≤ 30 := by
  have hr := restPolynomial_degree a ha
  change (X * (C (4*(kappa:ℂ)^2) * restPolynomial a)).natDegree ≤ 30
  calc
    _ ≤ X.natDegree + (C (4*(kappa:ℂ)^2) * restPolynomial a).natDegree := natDegree_mul_le
    _ ≤ 1 + 28 := add_le_add (by simp) ((natDegree_C_mul_le _ _).trans hr)
    _ ≤ 30 := by norm_num

lemma dAtom_degree (a : ℤ) (ha : a ∈ mod36Residues) : (dAtomPolynomial a).natDegree ≤ 30 := by
  have hr := restPolynomial_degree a ha
  have hf : (C (I*(kappa:ℂ)) *
    (C (phase (a)) - C (phase (-(a:ℂ))) * X^2)).natDegree ≤ 2 := by
    compute_degree!
  exact (natDegree_mul_le).trans (add_le_add hf hr)

lemma polynomial_fourier {p : Polynomial ℂ} (hp : p.natDegree ≤ 30) (s : ℂ) :
    phase (-s)^15 * p.eval (phase s) =
      ∑ j : Fin 31, p.coeff j.val * exp (I*Real.pi*freq j*s) := by
  rw [Polynomial.eval_eq_sum_range' (n:=31) (by omega)]
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_left_comm, phase_offset]

lemma rawA_fourier (a : ℤ) (ha : a ∈ mod36Residues) (s : ℂ) : rawA a s =
    ∑ j : Fin 31, cCoefficient a j * exp (I*Real.pi*freq j*s) := by
  change rawA a s = ∑ j : Fin 31, (cShiftPolynomial a).coeff j.val * _
  rw [← polynomial_fourier (cShift_degree a ha) s, rawA_spectral a ha]
  simp only [cShiftPolynomial, eval_mul, eval_X]
  have hp := phase_neg_mul s
  have he : phase (-s)^15 * phase s = phase (-s)^14 := by
    nth_rw 1 [show 15=14+1 by norm_num]
    rw [pow_succ, mul_assoc, hp, mul_one]
  rw [← mul_assoc, he]

lemma rawB_fourier (a : ℤ) (ha : a ∈ mod36Residues) (s : ℂ) : rawB a s =
    ∑ j : Fin 31, dCoefficient a j * exp (I*Real.pi*freq j*s) := by
  rw [rawB_spectral a ha, polynomial_fourier (dAtom_degree a ha)]
  rfl

end PolynomialExpansion


/-! ## Integral representation and continuous linear functionals for the raw columns -/
lemma continuous_intervalIntegral_complex {f : ℂ → ℝ → ℂ}
    (hf : Continuous f.uncurry) (a b : ℝ) :
    Continuous (fun s => ∫ t in a..b, f s t) := by
  have h₁ := continuous_parametric_integral_of_continuous (μ := volume) hf (isCompact_Icc (a := a) (b := b))
  have h₂ := continuous_parametric_integral_of_continuous (μ := volume) hf (isCompact_Icc (a := b) (b := a))
  simpa only [intervalIntegral, integral_Icc_eq_integral_Ioc] using! h₁.sub h₂

lemma exponential_first_integral (u : ℂ) (hu : u ≠ 0) (t : ℝ) :
    I*Real.pi * (∫ r in (0:ℝ)..t, exp (I*Real.pi*(r:ℂ)*u)) =
      (exp (I*Real.pi*(t:ℂ)*u)-1)/u := by
  have hc : I*(Real.pi:ℂ)*u ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero
    (by exact_mod_cast Real.pi_ne_zero)) hu
  have hi := integral_exp_mul_complex (a := 0) (b := t) hc
  simp only [Complex.ofReal_zero, mul_zero, exp_zero] at hi
  simp_rw [show ∀ r : ℝ, I*(Real.pi:ℂ)*(r:ℂ)*u = (I*Real.pi*u)*(r:ℂ) by intro r; ring]
  rw [hi]
  field_simp

lemma exponential_second_integral (u : ℂ) (hu : u ≠ 0) (t : ℝ) :
    -(Real.pi:ℂ)^2 * (∫ r in (0:ℝ)..t, ((t:ℂ)-r)*exp (I*Real.pi*(r:ℂ)*u)) =
      (exp (I*Real.pi*(t:ℂ)*u)-1-I*Real.pi*(t:ℂ)*u)/u^2 := by
  let c : ℂ := I*Real.pi*u
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero
    (by exact_mod_cast Real.pi_ne_zero)) hu
  let F : ℝ → ℂ := fun r => (((t:ℂ)-(r:ℂ))/c+1/c^2)*exp (c*(r:ℂ))
  have hd (x : ℝ) : HasDerivAt F (((t:ℂ)-(x:ℂ))*exp (c*(x:ℂ))) x := by
    have hx : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 x := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
    have hf := ((hx.const_sub (t:ℂ)).div_const c).add_const (1/c^2)
    have hh := hf.mul ((hx.const_mul c).cexp)
    convert! hh using 1
    field_simp
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (show IntervalIntegrable (fun x : ℝ => ((t:ℂ)-(x:ℂ))*exp (c*(x:ℂ))) volume 0 t from
      (by fun_prop : Continuous (fun x : ℝ => ((t:ℂ)-(x:ℂ))*exp (c*(x:ℂ)))).intervalIntegrable 0 t)
  have he : ∀ r : ℝ, I*(Real.pi:ℂ)*(r:ℂ)*u = c*(r:ℂ) := by intro r; dsimp [c]; ring
  simp_rw [he]
  rw [hi]
  dsimp [F]
  simp only [sub_self, zero_div, zero_add, mul_zero, exp_zero,
    mul_one, sub_zero]
  dsimp [c]
  field_simp
  simp [Complex.I_sq]
  ring

def integralDBasis (n : Node) (s : ℂ) : ℂ :=
  ∑ l : Fin 31, fourierCoeff l * exp (I*Real.pi*freq l*n.val) *
    (I*Real.pi * ∫ t in (0:ℝ)..freq l, exp (I*Real.pi*(t:ℂ)*(s-n.val)))

def integralCBasis (n : Node) (s : ℂ) : ℂ :=
  ∑ l : Fin 31, fourierCoeff l * exp (I*Real.pi*freq l*n.val) *
    (-(Real.pi:ℂ)^2 * ∫ t in (0:ℝ)..freq l,
      ((freq l:ℂ)-t)*exp (I*Real.pi*(t:ℂ)*(s-n.val)))

lemma continuous_integralDBasis (n : Node) : Continuous (integralDBasis n) := by
  unfold integralDBasis
  refine continuous_finsetSum _ fun l _ => ?_
  exact continuous_const.mul <| continuous_const.mul
    (continuous_intervalIntegral_complex (by fun_prop) 0 (freq l))

lemma continuous_integralCBasis (n : Node) : Continuous (integralCBasis n) := by
  unfold integralCBasis
  refine continuous_finsetSum _ fun l _ => ?_
  exact continuous_const.mul <| continuous_const.mul
    (continuous_intervalIntegral_complex (by fun_prop) 0 (freq l))

lemma exp_frequency_sub (s n : ℂ) (l : Fin 31) :
    exp (I*Real.pi*freq l*n) * exp (I*Real.pi*freq l*(s-n)) =
      exp (I*Real.pi*freq l*s) := by
  rw [← exp_add]
  congr 1
  ring

lemma integralDBasis_eq (n : Node) : integralDBasis n = rawTailD n := by
  apply (continuous_integralDBasis n).ext_on (dense_compl_singleton (n.val:ℂ))
    (differentiable_rawTailD n).continuous
  intro s hs
  have hsn : s ≠ (n.val:ℂ) := hs
  rw [rawTailD_eq n hsn]
  unfold integralDBasis
  simp_rw [exponential_first_integral (s-n.val) (sub_ne_zero.mpr hsn), ← mul_div_assoc,
    ← Finset.sum_div]
  refine congrArg (· / (s - n.val : ℂ)) ?_
  calc
    _ = (∑ l : Fin 31, fourierCoeff l * exp (I*Real.pi*freq l*s)) -
        ∑ l : Fin 31, fourierCoeff l * exp (I*Real.pi*freq l*n.val) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      rw [mul_sub, mul_one, mul_assoc, exp_frequency_sub]
    _ = P_complex s := by
      have hz : (∑ l : Fin 31, fourierCoeff l * exp (I*Real.pi*freq l*n.val)) = 0 := by
        simpa [waveDerivative] using fourier_node_cancel n
      rw [hz, sub_zero, P_fourier]

lemma integralCBasis_eq (n : Node) : integralCBasis n = rawTailC n := by
  apply (continuous_integralCBasis n).ext_on (dense_compl_singleton (n.val:ℂ))
    (differentiable_rawTailC n).continuous
  intro s hs
  have hsn : s ≠ (n.val:ℂ) := hs
  rw [rawTailC_eq n hsn]
  unfold integralCBasis
  simp_rw [exponential_second_integral (s-n.val) (sub_ne_zero.mpr hsn), ← mul_div_assoc,
    ← Finset.sum_div]
  refine congrArg (· / (s - n.val : ℂ)^2) ?_
  calc
    _ = (∑ l : Fin 31, fourierCoeff l * exp (I*Real.pi*freq l*s)) -
        (∑ l : Fin 31, fourierCoeff l * exp (I*Real.pi*freq l*n.val)) -
        (∑ l : Fin 31, fourierCoeff l * (I*Real.pi*freq l) *
          exp (I*Real.pi*freq l*n.val)) * (s-n.val) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      rw [mul_sub, mul_sub, mul_one, mul_assoc, exp_frequency_sub]
      ring
    _ = P_complex s := by
      have hd : (∑ l : Fin 31, fourierCoeff l * (I*Real.pi*freq l) *
          exp (I*Real.pi*freq l*n.val)) = 0 := by
        simpa [waveDerivative] using fourier_node_deriv_cancel n
      have hz : (∑ l : Fin 31, fourierCoeff l * exp (I*Real.pi*freq l*n.val)) = 0 := by
        simpa [waveDerivative] using fourier_node_cancel n
      rw [hd, hz, zero_mul, sub_zero, sub_zero, P_fourier]

abbrev Spectrum := Set.Icc (-(5/6):ℝ) (5/6)

def coeffAbs (l : Fin 31) : ℝ := ‖fourierCoeff l‖

lemma fourierCoeff_norm (l : Fin 31) : ‖fourierCoeff l‖ = coeffAbs l := rfl

def pVariation : ℝ := ∑ l : Fin 31, coeffAbs l

def dVariation : ℝ := (∑ l : Fin 31, coeffAbs l * |freq l|)*Real.pi

def cVariation : ℝ := (∑ l : Fin 31, coeffAbs l * (freq l)^2)*Real.pi^2/2

lemma coeffAbs_nonneg (l : Fin 31) : 0 ≤ coeffAbs l := norm_nonneg _

def extend (f : C(Spectrum,ℂ)) (t : ℝ) : ℂ := f (Set.projIcc (-(5/6)) (5/6) (by norm_num) t)

lemma continuous_extend (f : C(Spectrum,ℂ)) : Continuous (extend f) := by
  exact f.continuous.comp continuous_projIcc

lemma norm_extend_le (f : C(Spectrum,ℂ)) (t : ℝ) : ‖extend f t‖ ≤ ‖f‖ :=
  f.norm_coe_le_norm _

lemma freq_mem (l : Fin 31) : freq l ∈ Set.Icc (-(5/6):ℝ) (5/6) := by
  unfold freq
  have hn : (l.val:ℝ) ≤ 30 := by exact_mod_cast (show l.val ≤ 30 by omega)
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) l.val]

def spectralC (n : Node) (f : C(Spectrum,ℂ)) : ℂ :=
  ∑ l : Fin 31, fourierCoeff l * exp (I*Real.pi*freq l*n.val) *
    (-(Real.pi:ℂ)^2 * ∫ t in (0:ℝ)..freq l,
      ((freq l:ℂ)-t)*exp (-I*Real.pi*(t:ℂ)*n.val)*extend f t)

def spectralD (n : Node) (f : C(Spectrum,ℂ)) : ℂ :=
  ∑ l : Fin 31, fourierCoeff l * exp (I*Real.pi*freq l*n.val) *
    (I*Real.pi * ∫ t in (0:ℝ)..freq l,
      exp (-I*Real.pi*(t:ℂ)*n.val)*extend f t)

def spectralP (f : C(Spectrum,ℂ)) : ℂ :=
  ∑ l : Fin 31, fourierCoeff l * f ⟨freq l,freq_mem l⟩

lemma norm_exp_phase (t : ℝ) (n : ℤ) : ‖exp (I*Real.pi*(t:ℂ)*n)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

lemma norm_exp_neg_phase (t : ℝ) (n : ℤ) : ‖exp (-I*Real.pi*(t:ℂ)*n)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

lemma norm_first_integral_le (f : ℝ → ℂ) (M : ℝ) (hM : ∀ t, ‖f t‖ ≤ M) (t : ℝ) :
    ‖∫ r in (0:ℝ)..t, f r‖ ≤ M*|t| := by
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r _ => hM r) (a := 0) (b := t)

lemma norm_second_integral_le (f : ℝ → ℂ) (M : ℝ) (hM : ∀ t, ‖f t‖ ≤ M) (t : ℝ) :
    ‖∫ r in (0:ℝ)..t, ((t:ℂ)-r)*f r‖ ≤ M*t^2/2 := by
  by_cases ht : 0 ≤ t
  · calc
      _ ≤ ∫ r in (0:ℝ)..t, (t-r)*M := by
        apply intervalIntegral.norm_integral_le_of_norm_le ht
        · exact ae_of_all volume fun r hr => by
            rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr hr.2)]
            exact mul_le_mul_of_nonneg_left (hM r) (sub_nonneg.mpr hr.2)
        · exact (show Continuous (fun r : ℝ => (t-r)*M) by fun_prop).intervalIntegrable 0 t
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (f := fun _ : ℝ => t) (g := fun x : ℝ => x)
          intervalIntegrable_const (continuous_id.intervalIntegrable _ _), integral_id]
        simp only [intervalIntegral.integral_const, sub_zero, zero_pow, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, smul_eq_mul]
        ring
  · have ht' := le_of_not_ge ht
    rw [intervalIntegral.integral_symm, norm_neg]
    calc
      _ ≤ ∫ r in t..(0:ℝ), (r-t)*M := by
        apply intervalIntegral.norm_integral_le_of_norm_le ht'
        · exact ae_of_all volume fun r hr => by
            rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonpos (sub_nonpos.mpr hr.1.le)]
            calc
              _ ≤ (-(t-r))*M := mul_le_mul_of_nonneg_left (hM r) (by linarith [hr.1])
              _ = _ := by ring
        · exact (show Continuous (fun r : ℝ => (r-t)*M) by fun_prop).intervalIntegrable t 0
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ : ℝ => t)
          (continuous_id.intervalIntegrable _ _) intervalIntegrable_const, integral_id]
        simp only [intervalIntegral.integral_const, zero_sub, zero_pow, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, smul_eq_mul]
        ring

lemma spectralP_bound (f : C(Spectrum,ℂ)) : ‖spectralP f‖ ≤ pVariation*‖f‖ := by
  calc
    _ ≤ ∑ l : Fin 31, coeffAbs l * ‖f‖ := by
      unfold spectralP
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro l hl
      rw [norm_mul,fourierCoeff_norm]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by rw [←fourierCoeff_norm]; positivity)
    _ = _ := by rw [←Finset.sum_mul]; rfl

lemma spectralD_bound (n : Node) (f : C(Spectrum,ℂ)) :
    ‖spectralD n f‖ ≤ dVariation*‖f‖ := by
  have hb (l : Fin 31) : ‖∫ t in (0:ℝ)..freq l,
      exp (-I*Real.pi*(t:ℂ)*n.val)*extend f t‖ ≤ ‖f‖*|freq l| := by
    apply norm_first_integral_le
    intro t
    rw [norm_mul,norm_exp_neg_phase,one_mul]
    exact norm_extend_le f t
  calc
    _ ≤ ∑ l : Fin 31, (coeffAbs l * |freq l|) * (Real.pi*‖f‖) := by
      unfold spectralD
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro l hl
      simp only [norm_mul,norm_exp_phase,fourierCoeff_norm,mul_one,Complex.norm_I,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,one_mul]
      calc
        _ ≤ coeffAbs l * (Real.pi * (‖f‖*|freq l|)) := by
          have hp : 0 ≤ coeffAbs l := by rw [←fourierCoeff_norm]; positivity
          gcongr
          exact hb l
        _ = _ := by ring
    _ = _ := by rw [←Finset.sum_mul]; dsimp [dVariation]; ring

lemma spectralC_bound (n : Node) (f : C(Spectrum,ℂ)) :
    ‖spectralC n f‖ ≤ cVariation*‖f‖ := by
  have hb (l : Fin 31) : ‖∫ t in (0:ℝ)..freq l,
      ((freq l:ℂ)-t)*exp (-I*Real.pi*(t:ℂ)*n.val)*extend f t‖ ≤
      ‖f‖*(freq l)^2/2 := by
    have hi := norm_second_integral_le (fun t => exp (-I*Real.pi*(t:ℂ)*n.val)*extend f t) ‖f‖
      (fun t => by rw [norm_mul,norm_exp_neg_phase,one_mul]; exact norm_extend_le f t) (freq l)
    simpa only [mul_assoc] using hi
  calc
    _ ≤ ∑ l : Fin 31, (coeffAbs l * (freq l)^2) * (Real.pi^2/2*‖f‖) := by
      unfold spectralC
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro l hl
      simp only [norm_mul,norm_exp_phase,fourierCoeff_norm,mul_one,norm_neg,norm_pow,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
      calc
        _ ≤ coeffAbs l * (Real.pi^2 * (‖f‖*(freq l)^2/2)) := by
          have hp : 0 ≤ coeffAbs l := by rw [←fourierCoeff_norm]; positivity
          gcongr
          exact hb l
        _ = _ := by ring
    _ = _ := by rw [←Finset.sum_mul]; dsimp [cVariation]; ring

def integralLinear (w : ℝ → ℂ) (hw : Continuous w) (t : ℝ) : C(Spectrum,ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ r in (0:ℝ)..t, w r * extend f r
  map_add' f g := by
    simp only [extend,ContinuousMap.add_apply,mul_add]
    apply intervalIntegral.integral_add
    · exact (hw.mul (continuous_extend f)).intervalIntegrable 0 t
    · exact (hw.mul (continuous_extend g)).intervalIntegrable 0 t
  map_smul' c f := by
    simp only [extend,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (w _) c]
    exact intervalIntegral.integral_const_mul _ _

def spectralCLinear (n : Node) : C(Spectrum,ℂ) →ₗ[ℂ] ℂ :=
  ∑ l : Fin 31, (fourierCoeff l * exp (I*Real.pi*freq l*n.val) * (-(Real.pi:ℂ)^2)) •
    integralLinear (fun t => ((freq l:ℂ)-t)*exp (-I*Real.pi*(t:ℂ)*n.val))
      (by fun_prop) (freq l)

def spectralDLinear (n : Node) : C(Spectrum,ℂ) →ₗ[ℂ] ℂ :=
  ∑ l : Fin 31, (fourierCoeff l * exp (I*Real.pi*freq l*n.val) * (I*Real.pi)) •
    integralLinear (fun t => exp (-I*Real.pi*(t:ℂ)*n.val))
      (by fun_prop) (freq l)

lemma spectralCLinear_apply (n : Node) (f : C(Spectrum,ℂ)) :
    spectralCLinear n f = spectralC n f := by
  simp [spectralCLinear,spectralC,integralLinear,mul_assoc]

lemma spectralDLinear_apply (n : Node) (f : C(Spectrum,ℂ)) :
    spectralDLinear n f = spectralD n f := by
  simp only [spectralDLinear, spectralD, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
  rfl

def spectralCCLM (n : Node) : C(Spectrum,ℂ) →L[ℂ] ℂ :=
  (spectralCLinear n).mkContinuous cVariation (by
    intro f; rw [spectralCLinear_apply]; exact spectralC_bound n f)

def spectralDCLM (n : Node) : C(Spectrum,ℂ) →L[ℂ] ℂ :=
  (spectralDLinear n).mkContinuous dVariation (by
    intro f; rw [spectralDLinear_apply]; exact spectralD_bound n f)

def spectralPCLM : C(Spectrum,ℂ) →L[ℂ] ℂ :=
  ∑ l : Fin 31, fourierCoeff l • ContinuousMap.evalCLM ℂ ⟨freq l,freq_mem l⟩

lemma spectralCCLM_apply (n : Node) (f : C(Spectrum,ℂ)) : spectralCCLM n f = spectralC n f :=
  spectralCLinear_apply n f

lemma spectralDCLM_apply (n : Node) (f : C(Spectrum,ℂ)) : spectralDCLM n f = spectralD n f :=
  spectralDLinear_apply n f

end LJMod36Spectral
end
