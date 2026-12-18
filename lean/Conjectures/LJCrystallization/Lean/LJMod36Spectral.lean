import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Inversion
import Conjectures.LJCrystallization.Lean.LJBochnerKernel
import Conjectures.LJCrystallization.Lean.LJMod36AtomicCert
import Conjectures.LJCrystallization.Lean.LJ2DAnalyticBridgeAndUniqueness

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

lemma spectralPCLM_apply (f : C(Spectrum,ℂ)) : spectralPCLM f = spectralP f := by
  simp [spectralPCLM,spectralP]

lemma spectralCCLM_norm (n : Node) : ‖spectralCCLM n‖ ≤ cVariation :=
  LinearMap.mkContinuous_norm_le _ (by simp only [cVariation, coeffAbs]; positivity) _

lemma spectralDCLM_norm (n : Node) : ‖spectralDCLM n‖ ≤ dVariation :=
  LinearMap.mkContinuous_norm_le _ (by simp only [dVariation, coeffAbs]; positivity) _

lemma spectralPCLM_norm : ‖spectralPCLM‖ ≤ pVariation := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold pVariation coeffAbs; positivity)
  intro f
  rw [spectralPCLM_apply]
  exact spectralP_bound f

def phaseFunction (s : ℂ) : C(Spectrum,ℂ) :=
  ⟨fun t => exp (I*Real.pi*(t.val:ℂ)*s), by fun_prop⟩

lemma extend_on (f : C(Spectrum,ℂ)) (t : ℝ) (ht : t ∈ Spectrum) :
    extend f t = f ⟨t,ht⟩ := by
  simp only [extend,Set.projIcc_of_mem _ ht]

lemma interval_frequency_subset (l : Fin 31) : Set.uIcc 0 (freq l) ⊆ Spectrum := by
  have h := Set.uIcc_subset_uIcc (show (0:ℝ) ∈ Set.uIcc (-(5/6)) (5/6) by norm_num)
    (show freq l ∈ Set.uIcc (-(5/6)) (5/6) by simpa [Set.uIcc_of_le (by norm_num : (-(5/6):ℝ) ≤ 5/6)] using freq_mem l)
  simpa [Set.uIcc_of_le (by norm_num : (-(5/6):ℝ) ≤ 5/6)] using h

lemma spectralD_phase (n : Node) (s : ℂ) : spectralD n (phaseFunction s) = rawTailD n s := by
  rw [← integralDBasis_eq]
  unfold spectralD integralDBasis
  apply Finset.sum_congr rfl
  intro l hl
  congr 2
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [extend_on _ t (interval_frequency_subset l ht)]
  change exp (-I*Real.pi*(t:ℂ)*n.val)*exp (I*Real.pi*(t:ℂ)*s) = _
  rw [← exp_add]
  congr 1
  ring

lemma spectralC_phase (n : Node) (s : ℂ) : spectralC n (phaseFunction s) = rawTailC n s := by
  rw [← integralCBasis_eq]
  unfold spectralC integralCBasis
  apply Finset.sum_congr rfl
  intro l hl
  refine congrArg (fourierCoeff l * exp (I*Real.pi*freq l*n.val) * ·) ?_
  refine congrArg (-(Real.pi:ℂ)^2 * ·) ?_
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [extend_on _ t (interval_frequency_subset l ht)]
  change ((freq l:ℂ)-t)*exp (-I*Real.pi*(t:ℂ)*n.val)*exp (I*Real.pi*(t:ℂ)*s) = _
  rw [mul_assoc,← exp_add]
  refine congrArg (((freq l:ℂ)-t) * ·) (congrArg exp ?_)
  ring

lemma spectralP_phase (s : ℂ) : spectralP (phaseFunction s) = P_complex s := by
  exact (P_fourier s).symm

lemma exponential_apply (f : C(Spectrum,ℂ)) (t : Spectrum) :
    (NormedSpace.exp f) t = exp (f t) := by
  have h := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ t)
    (ContinuousMap.evalCLM ℂ t).continuous f
  simpa only [ContinuousMap.evalAlgHom_apply,Complex.exp_eq_exp_ℂ] using h

def frequencyFunction : C(Spectrum,ℂ) := ⟨fun t => I*Real.pi*(t.val:ℂ), by fun_prop⟩

lemma phaseFunction_exp (s : ℂ) : phaseFunction s = NormedSpace.exp (s • frequencyFunction) := by
  ext t
  rw [exponential_apply]
  change exp (I*Real.pi*(t.val:ℂ)*s) = exp (s*(I*Real.pi*(t.val:ℂ)))
  congr 1
  ring

lemma differentiable_phaseFunction : Differentiable ℂ phaseFunction := by
  have he : phaseFunction = fun s => NormedSpace.exp (s • frequencyFunction) := funext phaseFunction_exp
  rw [he]
  exact differentiable_exp_smul_const ℂ frequencyFunction

def atomSpectral (S : Fin 31 → ℂ) : C(Spectrum,ℂ) →L[ℂ] ℂ :=
  ∑ j : Fin 31, S j • ContinuousMap.evalCLM ℂ ⟨freq j,freq_mem j⟩

lemma atomSpectral_apply (S : Fin 31 → ℂ) (f : C(Spectrum,ℂ)) :
    atomSpectral S f = ∑ j : Fin 31, S j*f ⟨freq j,freq_mem j⟩ := by
  simp [atomSpectral]

/-! ## Hermite normalization -/

def Q (a : ℤ) : ℝ := 4 * kappa^2 *
  ∏ r ∈ mod36Residues.erase a, (2 * Real.sin (kappa * ((a:ℝ) - r)))^2

def D (a : ℤ) : ℝ := ∑ r ∈ mod36Residues.erase a,
  2 * kappa * Real.cos (kappa * ((a:ℝ) - r)) / Real.sin (kappa * ((a:ℝ) - r))

theorem residue_bounds {a : ℤ} (ha : a ∈ mod36Residues) : 0 ≤ a ∧ a < 36 := by
  simp only [mod36Residues, Finset.mem_insert, Finset.mem_singleton] at ha
  omega

theorem residue_sin_ne_zero {a r : ℤ} (ha : a ∈ mod36Residues)
    (hr : r ∈ mod36Residues.erase a) : Real.sin (kappa * ((a:ℝ) - r)) ≠ 0 := by
  obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hr
  intro hz
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hz
  have h : (a:ℝ) - r = 36 * (j:ℝ) := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    unfold kappa at hj
    linear_combination -36 * hj
  have h' : a - r = 36 * j := by exact_mod_cast h
  have := residue_bounds ha
  have := residue_bounds hr
  omega

theorem Q_pos {a : ℤ} (ha : a ∈ mod36Residues) : 0 < Q a := by
  refine mul_pos (by unfold kappa; positivity) (Finset.prod_pos fun r hr => ?_)
  exact sq_pos_of_ne_zero (mul_ne_zero (by norm_num) (residue_sin_ne_zero ha hr))

theorem rawA_self (a : ℤ) : rawA a a = (Q a : ℂ) := by
  simp [rawA, sineFactor, Q]

theorem rawA_self_deriv {a : ℤ} (ha : a ∈ mod36Residues) :
    HasDerivAt (rawA a) ((Q a:ℂ) * D a) (a:ℂ) := by
  let S := mod36Residues.erase a
  let g (r : ℤ) := (kappa:ℂ) * ((a:ℂ) - r)
  let d (r : ℤ) := 2 * (kappa:ℂ) * cos (g r) / sin (g r)
  have h (r : ℤ) (hr : r ∈ S) :
      HasDerivAt (fun z => sineFactor r z ^ 2) (sineFactor r a ^ 2 * d r) (a:ℂ) := by
    have hz : sin (g r) ≠ 0 := by
      simpa [g] using (Complex.ofReal_ne_zero.mpr (residue_sin_ne_zero ha hr))
    have h₁ := (((hasDerivAt_id' (a:ℂ)).sub_const (r:ℂ)).const_mul (kappa:ℂ)).csin
    have h₂ := (h₁.const_mul 2).pow 2
    change HasDerivAt _ ((2 * sin (g r)) ^ 2 * d r) _
    convert! h₂ using 1
    change (2 * sin (g r)) ^ 2 * d r =
      (2:ℕ) * (2 * sin (g r)) ^ (2 - 1) * (2 * (cos (g r) * (kappa * 1)))
    dsimp [d]
    norm_num
    field_simp
  have hd : (D a:ℂ) = ∑ r ∈ S, d r := by simp [D, d, g, S]
  rw [← rawA_self, hd]
  refine ((HasDerivAt.fun_finsetProd h).const_mul (4 * (kappa:ℂ)^2)).congr_deriv ?_
  unfold rawA
  rw [mul_assoc (4 * (kappa:ℂ)^2) (∏ r ∈ S, sineFactor r a ^ 2), Finset.mul_sum _ _ (∏ r ∈ S, sineFactor r a ^ 2)]
  refine congrArg (4 * (kappa:ℂ)^2 * ·) ?_
  apply Finset.sum_congr rfl
  intro r hr
  rw [smul_eq_mul, ← mul_assoc, Finset.prod_erase_mul _ _ hr]

theorem rawB_self (a : ℤ) : rawB a a = 0 := by simp [rawB, sineFactor]

theorem rawB_self_deriv (a : ℤ) : HasDerivAt (rawB a) (Q a:ℂ) (a:ℂ) := by
  have h := ((hasDerivAt_id' (a:ℂ)).sub_const (a:ℂ)).const_mul (kappa:ℂ)
  let g := fun s => ∏ r ∈ mod36Residues.erase a, sineFactor r s ^ 2
  have hg : Differentiable ℂ g := by unfold g sineFactor; fun_prop
  have hb := (((h.csin.const_mul 2).const_mul (2 * (kappa:ℂ))).mul h.ccos).mul
    (hg a).hasDerivAt
  rw [← rawA_self]
  refine hb.congr_deriv ?_
  simp [rawA, g]
  ring_nf
  simp

def finiteC (a : ℤ) (s : ℂ) : ℂ := (rawA (a%36) s - D (a%36) * rawB (a%36) s) / Q (a%36)

def finiteD (a : ℤ) (s : ℂ) : ℂ := rawB (a%36) s / Q (a%36)

def cBasis (n : TailNode) (s : ℂ) : ℂ :=
  (rawTailC n.val s - D (n.val.val%36) * rawTailD n.val s) / Q (n.val.val%36)

def dBasis (n : TailNode) (s : ℂ) : ℂ := rawTailD n.val s / Q (n.val.val%36)

/-- Re-express the certificate's unnormalized columns in the unit Hermite basis. -/
theorem raw_finite_columns (a : ℤ) (ha : a ∈ mod36Residues) (s : ℂ) :
    rawA a s = Q a * (finiteC a s + D a * finiteD a s) ∧
    rawB a s = Q a * finiteD a s := by
  have hn : (Q a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Q_pos ha).ne'
  unfold finiteC finiteD
  rw [Int.emod_eq_of_lt (residue_bounds ha).1 (residue_bounds ha).2]
  constructor <;> field_simp
  ring

theorem raw_tail_columns (n : TailNode) (s : ℂ) :
    rawTailC n.val s = Q (n.val.val%36) * (cBasis n s + D (n.val.val%36) * dBasis n s) ∧
    rawTailD n.val s = Q (n.val.val%36) * dBasis n s := by
  have hn : (Q (n.val.val%36):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Q_pos n.val.property.2).ne'
  unfold cBasis dBasis
  constructor <;> field_simp
  ring

private theorem normalize_jet {A B : ℂ → ℂ} {q d z : ℂ} (hq : q ≠ 0)
    (ha : A z = q) (hb : B z = 0) (ha' : HasDerivAt A (q*d) z) (hb' : HasDerivAt B q z) :
    (A z - d * B z) / q = 1 ∧ HasDerivAt (fun s => (A s - d * B s) / q) 0 z ∧
    B z / q = 0 ∧ HasDerivAt (fun s => B s / q) 1 z := by
  refine ⟨by simp [ha,hb,hq], ?_, by simp [hb], ?_⟩
  · simpa only [mul_comm d q, sub_self, zero_div] using!
      (ha'.sub (hb'.const_mul d)).div_const q
  · simpa only [div_self hq] using hb'.div_const q

private theorem normalize_zero {A B : ℂ → ℂ} (q d : ℂ) {z : ℂ}
    (ha : A z = 0) (hb : B z = 0) (ha' : HasDerivAt A 0 z) (hb' : HasDerivAt B 0 z) :
    (A z - d * B z) / q = 0 ∧ HasDerivAt (fun s => (A s - d * B s) / q) 0 z ∧
    B z / q = 0 ∧ HasDerivAt (fun s => B s / q) 0 z := by
  refine ⟨by simp [ha,hb], ?_, by simp [hb], ?_⟩
  · simpa using (ha'.sub (hb'.const_mul d)).div_const q
  · simpa using hb'.div_const q

theorem sineFactor_shift (a : ℤ) (s : ℂ) : sineFactor a (s+36) = -sineFactor a s := by
  have h : (kappa:ℂ)*(s+36-a) = (kappa:ℂ)*(s-a)+Real.pi := by
    unfold kappa
    push_cast
    ring
  simp [sineFactor,h,Complex.sin_add_pi]

theorem rawA_periodic (a : ℤ) : Function.Periodic (rawA a) 36 := by
  intro s
  simp [rawA, sineFactor_shift]

theorem rawB_periodic (a : ℤ) : Function.Periodic (rawB a) 36 := by
  intro s
  have h : (kappa:ℂ)*(s+36-a) = (kappa:ℂ)*(s-a)+Real.pi := by
    unfold kappa
    push_cast
    ring
  simp [rawB, sineFactor_shift,h,Complex.cos_add_pi]

theorem finiteC_periodic (a : ℤ) : Function.Periodic (finiteC a) 36 := by
  intro s
  rw [finiteC, finiteC, rawA_periodic, rawB_periodic]

theorem finiteD_periodic (a : ℤ) : Function.Periodic (finiteD a) 36 := by
  intro s
  rw [finiteD, finiteD, rawB_periodic]

private theorem periodic_jet {f : ℂ → ℂ} (hf : Function.Periodic f 36) (m : ℤ) {d : ℂ}
    (hd : HasDerivAt f d ((m%36:ℤ):ℂ)) :
    f m = f ((m%36:ℤ):ℂ) ∧ HasDerivAt f d (m:ℂ) := by
  let c := ((-(m/36):ℤ):ℂ) * 36
  have hc : (m:ℂ) + c = ((m%36:ℤ):ℂ) := by
    have hx := congrArg (fun x : ℤ => (x : ℂ)) (Int.emod_add_mul_ediv m 36)
    dsimp [c]
    push_cast at hx ⊢
    linear_combination -hx
  have he : (fun s => f (s+c)) = f := funext (hf.int_mul (-(m/36)))
  rw [← hc] at hd ⊢
  exact ⟨(congrFun he m).symm, he ▸ hd.comp_add_const _ _⟩

theorem finite_jet (a m : ℤ) (hm : m % 36 ∈ mod36Residues) (h : m % 36 = a % 36) :
    finiteC a m = 1 ∧ HasDerivAt (finiteC a) 0 (m:ℂ) ∧
    finiteD a m = 0 ∧ HasDerivAt (finiteD a) 1 (m:ℂ) := by
  unfold finiteC finiteD
  rw [← h]
  obtain ⟨hA,hA'⟩ := periodic_jet (rawA_periodic _) m (rawA_self_deriv hm)
  obtain ⟨hB,hB'⟩ := periodic_jet (rawB_periodic _) m (rawB_self_deriv _)
  exact normalize_jet (Complex.ofReal_ne_zero.mpr (Q_pos hm).ne')
    (hA.trans (rawA_self _)) (hB.trans (rawB_self _)) hA' hB'

theorem finite_jet_other (a m : ℤ) (hm : m % 36 ∈ mod36Residues) (h : m % 36 ≠ a % 36) :
    finiteC a m = 0 ∧ HasDerivAt (finiteC a) 0 (m:ℂ) ∧
    finiteD a m = 0 ∧ HasDerivAt (finiteD a) 0 (m:ℂ) := by
  obtain ⟨hz,hd⟩ := double_zero (Finset.mem_erase.mpr ⟨h, hm⟩)
  let g := fun s => 2 * (kappa:ℂ) * sineFactor (a%36) s *
    cos ((kappa:ℂ) * (s - ((a%36:ℤ):ℂ)))
  have hg : Differentiable ℂ g := by unfold g sineFactor; fun_prop
  unfold finiteC finiteD
  apply normalize_zero
  · rw [rawA, hz, mul_zero]
  · rw [rawB, hz, mul_zero]
  · simpa only [mul_zero] using! (hd.const_mul (4 * (kappa:ℂ)^2))
  · simpa only [hz, mul_zero, add_zero] using! ((hg m).hasDerivAt.mul hd)

private def sincC := dslope Complex.sin 0

private theorem sincC_diff : Differentiable ℂ sincC := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    Complex.differentiable_sin.differentiableOn

private theorem sincC_zero : sincC 0 = 1 := by
  rw [sincC, dslope_same, (Complex.hasDerivAt_sin 0).deriv, Complex.cos_zero]

private theorem sincC_deriv : HasDerivAt sincC 0 0 := by
  have he : (fun z => sincC (-z)) = sincC := by
    funext z
    by_cases hz : z = 0
    · simp [hz]
    simp [sincC, dslope_of_ne _ hz, dslope_of_ne _ (neg_ne_zero.mpr hz), slope_def_field]
  have hd := (sincC_diff 0).hasDerivAt
  have ht := (sincC_diff (-0)).hasDerivAt.comp 0 (hasDerivAt_neg' (0:ℂ))
  simp only [neg_zero, mul_neg_one, Function.comp_def, he] at ht
  have hh := hd.unique ht
  exact hd.congr_deriv (by linear_combination hh / 2)

theorem rawTailC_sinc (n : Node) (s : ℂ) :
    rawTailC n s = sincC ((kappa:ℂ) * (s - n.val)) ^ 2 * rawA (n.val%36) s := by
  suffices h : rawTailC n =
      fun z => sincC ((kappa:ℂ) * (z - n.val)) ^ 2 * rawA (n.val%36) z from congrFun h s
  apply (differentiable_rawTailC n).continuous.ext_on (dense_compl_singleton (n.val:ℂ))
  · have hc := sincC_diff.continuous
    unfold rawA sineFactor
    fun_prop
  intro z hz
  have hzn : z ≠ (n.val:ℂ) := hz
  have hk : (kappa:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold kappa; positivity)
  have hn := mul_ne_zero hk (sub_ne_zero.mpr hzn)
  have hs : sineFactor (n.val%36) z ^ 2 = sineFactor n.val z ^ 2 := by
    let f := fun w : ℂ => sineFactor 0 w ^ 2
    have hf : Function.Periodic f 36 := by intro w; simp [f, sineFactor_shift]
    have hh := hf.int_mul (n.val/36) (z-n.val)
    have hx := congrArg (fun x : ℤ => (x : ℂ)) (Int.emod_add_mul_ediv n.val 36)
    push_cast at hx
    rw [show z - n.val + (↑(n.val/36:ℤ):ℂ) * 36 = z - (↑(n.val%36:ℤ):ℂ) by
      linear_combination hx] at hh
    simpa [f, sineFactor] using hh
  rw [rawTailC_eq n hzn, P_complex, ← Finset.mul_prod_erase _ _ n.property.2, hs]
  simp only [sincC, dslope_of_ne _ hn, slope_def_field, Complex.sin_zero, sub_zero, rawA,
    sineFactor]
  field_simp
  ring

theorem rawTailD_factor (n : Node) :
    rawTailD n = fun s => (s - (n.val:ℂ)) * rawTailC n s := by
  funext s
  by_cases hs : s = (n.val:ℂ)
  · simp [hs,rawTailD_node]
  rw [rawTailD_eq n hs,rawTailC_eq n hs]
  field_simp

theorem tail_jet (n : TailNode) :
    cBasis n n.val.val = 1 ∧ HasDerivAt (cBasis n) 0 (n.val.val:ℂ) ∧
    dBasis n n.val.val = 0 ∧ HasDerivAt (dBasis n) 1 (n.val.val:ℂ) := by
  let m := n.val.val
  have hm := n.val.property.2
  obtain ⟨hA,hA'⟩ := periodic_jet (rawA_periodic _) m (rawA_self_deriv hm)
  have hc : rawTailC n.val m = (Q (m%36):ℂ) := by
    rw [rawTailC_sinc, show n.val.val = m from rfl, sub_self, mul_zero, sincC_zero,
      one_pow, one_mul, hA, rawA_self]
  have hc' : HasDerivAt (rawTailC n.val) ((Q (m%36):ℂ) * D (m%36)) (m:ℂ) := by
    have hd : HasDerivAt sincC 0 ((kappa:ℂ) * ((m:ℂ) - m)) := by simpa using sincC_deriv
    have ht := hd.comp (m:ℂ) (((hasDerivAt_id' (m:ℂ)).sub_const (m:ℂ)).const_mul (kappa:ℂ))
    rw [show rawTailC n.val = _ from funext (rawTailC_sinc n.val)]
    simpa [Function.comp_def, sincC_zero] using! (ht.pow 2).mul hA'
  have hd' : HasDerivAt (rawTailD n.val) (Q (m%36):ℂ) (m:ℂ) := by
    rw [rawTailD_factor]
    simpa [hc] using! ((hasDerivAt_id' (m:ℂ)).sub_const (m:ℂ)).mul hc'
  exact normalize_jet (Complex.ofReal_ne_zero.mpr (Q_pos hm).ne')
    hc (rawTailD_node n.val) hc' hd'

theorem tail_jet_other (n : TailNode) (m : ℤ) (hm : m % 36 ∈ mod36Residues)
    (hne : m ≠ n.val.val) :
    cBasis n m = 0 ∧ HasDerivAt (cBasis n) 0 (m:ℂ) ∧
    dBasis n m = 0 ∧ HasDerivAt (dBasis n) 0 (m:ℂ) := by
  have hz : (m:ℂ) ≠ n.val.val := by exact_mod_cast hne
  have h0 : P_complex m = 0 := (double_zero hm).1
  have h0' : HasDerivAt P_complex 0 (m:ℂ) := (double_zero hm).2
  have h1 := (hasDerivAt_id' (m:ℂ)).sub_const (n.val.val:ℂ)
  have ht := eventually_ne_nhds hz
  unfold cBasis dBasis
  apply normalize_zero
  · rw [rawTailC_eq _ hz, h0, zero_div]
  · rw [rawTailD_eq _ hz, h0, zero_div]
  · have h := (h0'.div (h1.pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr hz))).congr_of_eventuallyEq
      (show rawTailC n.val =ᶠ[𝓝 (m:ℂ)] _ from ht.mono fun _ h => rawTailC_eq _ h)
    simpa [h0] using h
  · have h := (h0'.div h1 (sub_ne_zero.mpr hz)).congr_of_eventuallyEq
      (show rawTailD n.val =ᶠ[𝓝 (m:ℂ)] _ from ht.mono fun _ h => rawTailD_eq _ h)
    simpa [h0] using h

/-! ## Spectral maps for the unit Hermite basis -/

def finiteCWave (a : ℤ) (j : Fin 31) : ℂ :=
  (cCoefficient (a%36) j - D (a%36) * dCoefficient (a%36) j) / Q (a%36)

def finiteDWave (a : ℤ) (j : Fin 31) : ℂ := dCoefficient (a%36) j / Q (a%36)

theorem finiteC_fourier (a : ℤ) (ha : a % 36 ∈ mod36Residues) (s : ℂ) :
    finiteC a s = ∑ j : Fin 31, finiteCWave a j * exp (I*Real.pi*freq j*s) := by
  rw [finiteC, rawA_fourier _ ha, rawB_fourier _ ha, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold finiteCWave
  ring

theorem finiteD_fourier (a : ℤ) (ha : a % 36 ∈ mod36Residues) (s : ℂ) :
    finiteD a s = ∑ j : Fin 31, finiteDWave a j * exp (I*Real.pi*freq j*s) := by
  rw [finiteD, rawB_fourier _ ha, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold finiteDWave
  ring

theorem cBasis_integral (n : TailNode) (s : ℂ) :
    cBasis n s = (integralCBasis n.val s - D (n.val.val%36) * integralDBasis n.val s) /
      Q (n.val.val%36) := by rw [integralCBasis_eq, integralDBasis_eq]; rfl

theorem dBasis_integral (n : TailNode) (s : ℂ) :
    dBasis n s = integralDBasis n.val s / Q (n.val.val%36) := by rw [integralDBasis_eq]; rfl

abbrev SpectralMap := C(Spectrum, ℂ) →L[ℂ] ℂ

theorem finiteNode_mem (i : Fin 10) : (finiteNodes i:ℤ) % 36 ∈ mod36Residues := by
  revert i
  decide

def finiteSpectral (u : FiniteSpace) : SpectralMap :=
  (originCoeff u : ℂ) • atomSpectral (finiteCWave 0) +
    ∑ i : Fin 10, ((finiteC_coeff u i:ℂ) • atomSpectral (finiteCWave (finiteNodes i)) +
      (finiteD_coeff u i:ℂ) • atomSpectral (finiteDWave (finiteNodes i)))

theorem finiteSpectral_phase (u : FiniteSpace) (s : ℂ) :
    finiteSpectral u (phaseFunction s) =
      (originCoeff u:ℂ) * finiteC 0 s +
        ∑ i : Fin 10, ((finiteC_coeff u i:ℂ) * finiteC (finiteNodes i) s +
          (finiteD_coeff u i:ℂ) * finiteD (finiteNodes i) s) := by
  have hc (a : ℤ) (ha : a % 36 ∈ mod36Residues) :
      atomSpectral (finiteCWave a) (phaseFunction s) = finiteC a s := by
    rw [atomSpectral_apply, finiteC_fourier a ha]; rfl
  have hd (a : ℤ) (ha : a % 36 ∈ mod36Residues) :
      atomSpectral (finiteDWave a) (phaseFunction s) = finiteD a s := by
    rw [atomSpectral_apply, finiteD_fourier a ha]; rfl
  simp only [finiteSpectral, add_apply, sum_apply,
    smul_apply, smul_eq_mul, hc 0 (by decide), fun i => hc _ (finiteNode_mem i),
    fun i => hd _ (finiteNode_mem i)]

def waveVariation (v : Fin 31 → ℂ) := ∑ j, ‖v j‖

def finiteVariation : ℝ := waveVariation (finiteCWave 0) +
  ∑ i, (waveVariation (finiteCWave (finiteNodes i)) + waveVariation (finiteDWave (finiteNodes i)))

theorem atomSpectral_norm (v : Fin 31 → ℂ) : ‖atomSpectral v‖ ≤ waveVariation v := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold waveVariation; positivity)
  intro f
  rw [atomSpectral_apply, waveVariation, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

private theorem spectral_smul_bound (z : ℂ) (T : SpectralMap) :
    ‖z • T‖ ≤ ‖z‖ * ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖z * T f‖ ≤ _
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (T.le_opNorm f) (norm_nonneg _)

private theorem spectral_add_le (A B : SpectralMap) :
    ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B

private theorem spectral_sub_le (A B : SpectralMap) :
    ‖A - B‖ ≤ ‖A‖ + ‖B‖ := norm_sub_le A B

private theorem spectral_sum_le (v : Fin 10 → SpectralMap) :
    ‖∑ i, v i‖ ≤ ∑ i, ‖v i‖ := norm_sum_le _ v

theorem finiteSpectral_norm (u : FiniteSpace) :
    ‖finiteSpectral u‖ ≤ ‖u‖ * finiteVariation := by
  have h (i : Fin 21) (v : Fin 31 → ℂ) :
      ‖(u i:ℂ) • atomSpectral v‖ ≤ ‖u‖ * waveVariation v := by
    refine (spectral_smul_bound _ _).trans ?_
    rw [Complex.norm_real]
    exact mul_le_mul (PiLp.norm_apply_le u i) (atomSpectral_norm v)
      (norm_nonneg (atomSpectral v)) (norm_nonneg u)
  unfold finiteSpectral finiteVariation
  rw [mul_add, Finset.mul_sum]
  refine (spectral_add_le _ _).trans ?_
  refine add_le_add (h 0 _) ?_
  refine (spectral_sum_le _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_add]
  refine (spectral_add_le _ _).trans ?_
  exact add_le_add (h ⟨2*i.val+1, by omega⟩ _) (h ⟨2*i.val+2, by omega⟩ _)

/-- The second index is zero for the value and one for the derivative. -/
def tailColumn (i : TailCoord) : SpectralMap :=
  let a := i.1.val.val%36
  (Q a:ℂ)⁻¹ • (if i.2 = 0 then spectralCCLM i.1.val - (D a:ℂ) • spectralDCLM i.1.val
    else spectralDCLM i.1.val)

theorem tailColumn_phase (i : TailCoord) (s : ℂ) :
    tailColumn i (phaseFunction s) = if i.2 = 0 then cBasis i.1 s else dBasis i.1 s := by
  unfold tailColumn
  dsimp only
  split <;> simp only [smul_apply, sub_apply,
    smul_eq_mul, spectralCCLM_apply, spectralDCLM_apply, spectralC_phase, spectralD_phase,
    cBasis, dBasis, div_eq_inv_mul]

def residueVariation (a : ℤ) : ℝ :=
  |(Q a)⁻¹| * (cVariation + |D a| * dVariation + dVariation)

def tailVariation : ℝ := ∑ a ∈ mod36Residues, residueVariation a

theorem tailColumn_norm (i : TailCoord) : ‖tailColumn i‖ ≤ tailVariation := by
  have hc : 0 ≤ cVariation := by unfold cVariation coeffAbs; positivity
  have hd : 0 ≤ dVariation := by unfold dVariation coeffAbs; positivity
  let a := i.1.val.val%36
  have ha : a ∈ mod36Residues := i.1.val.property.2
  refine le_trans (b := residueVariation a) ?_
    (Finset.single_le_sum (f := residueVariation) (fun r _ => by unfold residueVariation; positivity) ha)
  unfold tailColumn residueVariation
  dsimp only
  refine (spectral_smul_bound _ _).trans ?_
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split
  · refine (spectral_sub_le _ _).trans (le_trans ?_ (le_add_of_nonneg_right hd))
    refine add_le_add (spectralCCLM_norm _) ((spectral_smul_bound _ _).trans ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (spectralDCLM_norm _) (abs_nonneg _)
  · exact (spectralDCLM_norm _).trans (le_add_of_nonneg_left (by positivity))

theorem tailSpectral_term_bound (w : TailSpace) (i : TailCoord) :
    ‖(w i:ℂ) • tailColumn i‖ ≤ |w i| * tailVariation := by
  refine (spectral_smul_bound _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (tailColumn_norm i) (abs_nonneg _)

private theorem l1_series {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [NormedSpace ℂ E] (w : TailSpace) (T : TailCoord → E) (M : ℝ) (hT : ∀ i, ‖T i‖ ≤ M) :
    Summable (fun i => (w i:ℂ) • T i) ∧ ‖∑' i, (w i:ℂ) • T i‖ ≤ ‖w‖ * M := by
  have hb (i : TailCoord) : ‖(w i:ℂ) • T i‖ ≤ |w i| * M := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hT i) (abs_nonneg _)
  have hs := (tailSpace_summable w).mul_right M
  have h : Summable (fun i => (w i:ℂ) • T i) := Summable.of_norm_bounded hs hb
  rw [tailSpace_norm, ← tsum_mul_right]
  have hn := Summable.of_nonneg_of_le (fun i => norm_nonneg ((w i:ℂ) • T i)) hb hs
  exact ⟨h, (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hb hs)⟩

theorem summable_tailSpectral (w : TailSpace) :
    Summable (fun i => (w i:ℂ) • tailColumn i) :=
  (l1_series w tailColumn tailVariation tailColumn_norm).1

def tailSpectral (w : TailSpace) : SpectralMap :=
  ∑' i, (w i:ℂ) • tailColumn i

theorem tailSpectral_norm (w : TailSpace) : ‖tailSpectral w‖ ≤ ‖w‖ * tailVariation :=
  (l1_series w tailColumn tailVariation tailColumn_norm).2

theorem tailSpectral_apply (w : TailSpace) (f : C(Spectrum,ℂ)) :
    tailSpectral w f = ∑' i, (w i:ℂ) * tailColumn i f := by
  exact (ContinuousLinearMap.apply ℂ ℂ f).map_tsum (summable_tailSpectral w)

theorem tailSpectral_phase (w : TailSpace) (s : ℂ) :
    tailSpectral w (phaseFunction s) =
      ∑' i : TailCoord, (w i:ℂ) * (if i.2 = 0 then cBasis i.1 s else dBasis i.1 s) := by
  simp only [tailSpectral_apply,tailColumn_phase]

theorem summable_tail_phase (w : TailSpace) (s : ℂ) :
    Summable (fun i : TailCoord =>
      ‖(w i:ℂ) * (if i.2 = 0 then cBasis i.1 s else dBasis i.1 s)‖) := by
  have h := (summable_tailSpectral w).mapL (ContinuousLinearMap.apply ℂ ℂ (phaseFunction s))
  simpa only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul,
    tailColumn_phase] using h.norm

/-! ## Radial Fourier transform in dimension two -/

open GaussianFourier

def waveDen (k t : ℝ) : ℝ := k^2+t^2

def Xwave (k t : ℝ) : ℝ := (4/3)/waveDen k t

def lambda (k t : ℝ) : ℂ := ((k:ℂ)+I*t)/(bGeom*waveDen k t : ℝ)

def zeta (k v t : ℝ) : ℂ := -(t:ℂ)*(Xwave k t:ℂ)+I*(k*Xwave k t-v:ℝ)

def transformedWave (k v t : ℝ) (s : ℂ) : ℂ := lambda k t*exp (I*Real.pi*zeta k v t*s)

lemma bGeom_pos : 0 < bGeom := by unfold bGeom; positivity

lemma bGeom_sq : bGeom^2 = 3/4 := by
  unfold bGeom
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  nlinarith

lemma waveDen_pos {k : ℝ} (hk : 0 < k) (t : ℝ) : 0 < waveDen k t := by
  unfold waveDen
  positivity

lemma transformedWave_hasDeriv (k v t : ℝ) (s : ℂ) :
    HasDerivAt (transformedWave k v t) (I*Real.pi*zeta k v t*transformedWave k v t s) s := by
  unfold transformedWave
  have hh := ((hasDerivAt_id s).const_mul (I*(Real.pi:ℂ)*zeta k v t)).cexp.const_mul (lambda k t)
  simpa only [transformedWave,mul_one,one_mul,id_eq,mul_assoc,mul_comm,mul_left_comm] using hh

lemma complex_gaussian_transform (a : ℂ) (ha : 0 < a.re) (w : Point2) :
    𝓕 (fun x : Point2 => Complex.exp (-(Real.pi : ℂ) * a * ‖x‖ ^ 2)) w =
      a⁻¹ * Complex.exp (-(Real.pi : ℂ) * ‖w‖ ^ 2 / a) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha0 : a ≠ 0 := by intro h; subst a; simp at ha
  have hh : 0 < ((Real.pi : ℂ) * a).re := by
    simpa using mul_pos Real.pi_pos ha
  have hg := fourier_gaussian_innerProductSpace hh w
  have hf : Module.finrank ℝ Point2 = 2 := by simp [Point2]
  rw [hf] at hg
  norm_num at hg
  have hfun : (fun x : Point2 => Complex.exp (-(Real.pi : ℂ) * a * ‖x‖ ^ 2)) =
      (fun x : Point2 => Complex.exp (-((Real.pi : ℂ) * a * ‖x‖ ^ 2))) := by
    funext x
    congr 1
    ring
  rw [hfun, hg]
  have hquot : (Real.pi : ℂ) / ((Real.pi : ℂ) * a) = a⁻¹ := by field_simp
  rw [hquot]
  congr 2
  field_simp

def spectralParameter (k t : ℝ) : ℂ := (bGeom:ℂ)*((k:ℂ)-I*t)

lemma spectralParameter_pos {k : ℝ} (hk : 0 < k) (t : ℝ) : 0 < (spectralParameter k t).re := by
  simpa [spectralParameter] using mul_pos bGeom_pos hk

lemma spectralParameter_inv {k : ℝ} (hk : 0 < k) (t : ℝ) :
    (spectralParameter k t)⁻¹ = lambda k t := by
  have hb : (bGeom:ℂ) ≠ 0 := by exact_mod_cast bGeom_pos.ne'
  have hd : (waveDen k t:ℂ) ≠ 0 := by exact_mod_cast (waveDen_pos hk t).ne'
  apply inv_eq_of_mul_eq_one_right
  unfold lambda spectralParameter
  push_cast
  field_simp
  simp only [waveDen]
  push_cast
  ring_nf
  simp [I_sq]

lemma spectral_exponent {k : ℝ} (hk : 0 < k) (v t : ℝ) (x : Point2) :
    -(Real.pi:ℂ)*(‖x‖:ℂ)^2/spectralParameter k t =
      -(Real.pi:ℂ)*v*(shellParameter x:ℂ)+I*Real.pi*zeta k v t*(shellParameter x:ℂ) := by
  have hb : (bGeom:ℂ) ≠ 0 := by exact_mod_cast bGeom_pos.ne'
  have hd : (waveDen k t:ℂ) ≠ 0 := by exact_mod_cast (waveDen_pos hk t).ne'
  have hbs := congrArg (fun r : ℝ => (r:ℂ)) bGeom_sq
  push_cast at hbs
  rw [div_eq_mul_inv,spectralParameter_inv hk]
  unfold lambda zeta Xwave shellParameter
  change _ = -(Real.pi:ℂ)*v*((bGeom*‖x‖^2:ℝ):ℂ) + I*Real.pi*_ * ((bGeom*‖x‖^2:ℝ):ℂ)
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  rw [hbs]
  ring

lemma transformed_spectral_wave {k : ℝ} (hk : 0 < k) (v t : ℝ) (w : Point2) :
    𝓕 (fun x : Point2 => exp (-(Real.pi:ℂ)*k*(shellParameter x:ℂ))*
      exp (I*Real.pi*t*(shellParameter x:ℂ))) w =
      exp (-(Real.pi:ℂ)*v*(shellParameter w:ℂ))*transformedWave k v t (shellParameter w) := by
  have hfun : (fun x : Point2 => exp (-(Real.pi:ℂ)*k*(shellParameter x:ℂ))*
      exp (I*Real.pi*t*(shellParameter x:ℂ))) =
      (fun x : Point2 => exp (-(Real.pi:ℂ)*spectralParameter k t*‖x‖^2)) := by
    funext x
    rw [← exp_add]
    congr 1
    unfold spectralParameter shellParameter bGeom
    push_cast
    ring
  rw [hfun,complex_gaussian_transform _ (spectralParameter_pos hk t),
    spectralParameter_inv hk,spectral_exponent hk,exp_add]
  unfold transformedWave
  ring

def lambdaFunction (k : ℝ) (hk : 0 < k) : C(Spectrum,ℂ) :=
  ⟨fun t => lambda k t.val, by
    unfold lambda
    apply Continuous.div
    · fun_prop
    · unfold waveDen; fun_prop
    · intro t; exact_mod_cast (mul_pos bGeom_pos (waveDen_pos hk t.val)).ne'⟩

def zetaFunction (k v : ℝ) (hk : 0 < k) : C(Spectrum,ℂ) :=
  ⟨fun t => I*Real.pi*zeta k v t.val, by
    have hX : Continuous (Xwave k) := by
      unfold Xwave
      exact continuous_const.div (g := waveDen k) (by unfold waveDen; fun_prop) (fun t => (waveDen_pos hk t).ne')
    unfold zeta
    fun_prop⟩

def transformedFunction (k v : ℝ) (hk : 0 < k) (s : ℂ) : C(Spectrum,ℂ) :=
  lambdaFunction k hk * NormedSpace.exp (s • zetaFunction k v hk)

lemma transformedFunction_apply (k v : ℝ) (hk : 0 < k) (s : ℂ) (t : Spectrum) :
    transformedFunction k v hk s t = transformedWave k v t.val s := by
  simp only [transformedFunction,ContinuousMap.mul_apply,exponential_apply]
  change lambda k t.val * exp (s*(I*Real.pi*zeta k v t.val)) = _
  unfold transformedWave
  congr 2
  ring

lemma differentiable_transformedFunction (k v : ℝ) (hk : 0 < k) :
    Differentiable ℂ (transformedFunction k v hk) :=
  (differentiable_exp_smul_const ℂ (zetaFunction k v hk)).const_mul (lambdaFunction k hk)

def atomFunction (k : ℝ) (x : Point2) : C(Spectrum,ℂ) :=
  exp (-(Real.pi:ℂ)*k*(shellParameter x:ℂ)) • phaseFunction (shellParameter x:ℂ)

def gaussian (k : ℝ) (x : Point2) : ℝ := Real.exp (-Real.pi*k*shellParameter x)

lemma atomFunction_apply (k : ℝ) (x : Point2) (t : Spectrum) :
    atomFunction k x t = exp (-(Real.pi:ℂ)*k*(shellParameter x:ℂ))*
      exp (I*Real.pi*(t.val:ℂ)*(shellParameter x:ℂ)) := rfl

lemma continuous_atomFunction (k : ℝ) : Continuous (atomFunction k) := by
  have hs : Continuous (fun x : Point2 => exp (-(Real.pi:ℂ)*k*(shellParameter x:ℂ))) := by
    unfold shellParameter; fun_prop
  have ht : Continuous (fun x : Point2 => phaseFunction (shellParameter x:ℂ)) := by
    apply differentiable_phaseFunction.continuous.comp
    unfold shellParameter; fun_prop
  simpa only [atomFunction] using! hs.smul ht

lemma atomFunction_bound (k : ℝ) (x : Point2) : ‖atomFunction k x‖ ≤ gaussian k x := by
  apply (ContinuousMap.norm_le _ (by unfold gaussian; positivity)).mpr
  intro t
  rw [atomFunction_apply,norm_mul]
  have hp : ‖exp (I*Real.pi*(t.val:ℂ)*(shellParameter x:ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hp,mul_one,Complex.norm_exp]
  simp [gaussian]

lemma integrable_gaussian {k : ℝ} (hk : 0 < k) : Integrable (gaussian k) := by
  have hc : 0 < ((Real.pi*k*bGeom:ℝ):ℂ).re := by
    simpa only [Complex.ofReal_re] using mul_pos (mul_pos Real.pi_pos hk) bGeom_pos
  have hi := (integrable_cexp_neg_mul_sq_norm_add hc 0 (0:Point2)).norm
  convert! hi using 1
  ext x
  simp [gaussian,shellParameter,bGeom,Complex.norm_exp,mul_assoc,pow_two]

lemma integrable_atomFunction {k : ℝ} (hk : 0 < k) : Integrable (atomFunction k) :=
  (integrable_gaussian hk).mono' (continuous_atomFunction k).aestronglyMeasurable
    (ae_of_all _ (atomFunction_bound k))

lemma clm_fourier {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℂ] F) (f : Point2 → E) (hf : Integrable f) (w : Point2) :
    𝓕 (fun x => L (f x)) w = L (𝓕 f w) := by
  simp only [Real.fourier_eq]
  have hh := L.integral_comp_comm ((Real.fourierIntegral_convergent_iff w).mpr hf)
  simpa only [Circle.smul_def,map_smul] using hh

lemma fourier_atomFunction {k : ℝ} (hk : 0 < k) (v : ℝ) (w : Point2) :
    𝓕 (atomFunction k) w = exp (-(Real.pi:ℂ)*v*(shellParameter w:ℂ)) •
      transformedFunction k v hk (shellParameter w:ℂ) := by
  ext t
  have hh := clm_fourier (ContinuousMap.evalCLM ℂ t) (atomFunction k) (integrable_atomFunction hk) w
  have ha := transformed_spectral_wave hk v t.val w
  change 𝓕 (fun x => atomFunction k x t) w = (𝓕 (atomFunction k) w) t at hh
  rw [← hh]
  change 𝓕 (fun x => exp (-(Real.pi:ℂ)*k*(shellParameter x:ℂ))*
    exp (I*Real.pi*(t.val:ℂ)*(shellParameter x:ℂ))) w =
    exp (-(Real.pi:ℂ)*v*(shellParameter w:ℂ))*transformedFunction k v hk (shellParameter w:ℂ) t
  rw [transformedFunction_apply]
  exact ha

lemma fourier_spectral (S : C(Spectrum,ℂ) →L[ℂ] ℂ) {k : ℝ} (hk : 0 < k) (v : ℝ) (w : Point2) :
    𝓕 (fun x => exp (-(Real.pi:ℂ)*k*(shellParameter x:ℂ))*S (phaseFunction (shellParameter x:ℂ))) w =
      exp (-(Real.pi:ℂ)*v*(shellParameter w:ℂ))*S (transformedFunction k v hk (shellParameter w:ℂ)) := by
  have hh := clm_fourier S (atomFunction k) (integrable_atomFunction hk) w
  have he : (fun x => S (atomFunction k x)) =
      (fun x => exp (-(Real.pi:ℂ)*k*(shellParameter x:ℂ))*S (phaseFunction (shellParameter x:ℂ))) := by
    ext x
    simp only [atomFunction,map_smul,smul_eq_mul]
  rw [he,fourier_atomFunction hk v,map_smul] at hh
  exact hh

/-! ## The two dampings and the entire radial profiles -/

theorem hDamp_pos : 0 < hDamp := by norm_num [hDamp]

theorem HDamp_pos : 0 < HDamp := by norm_num [HDamp]

def inputProfile (a : InputCoeff) (s : ℂ) : ℂ :=
  exp (-(Real.pi:ℂ)*HDamp*s) * finiteSpectral a.1 (phaseFunction s) +
    exp (-(Real.pi:ℂ)*hDamp*s) * tailSpectral a.2 (phaseFunction s)

def transformedInput (a : InputCoeff) (s : ℂ) : ℂ :=
  finiteSpectral a.1 (transformedFunction HDamp hDamp HDamp_pos s) +
    tailSpectral a.2 (transformedFunction hDamp hDamp hDamp_pos s)

def outputProfile (a : InputCoeff) (s : ℂ) : ℂ :=
  exp (-(Real.pi:ℂ)*hDamp*s) * transformedInput a s

def inputComplex (a : InputCoeff) (x : Point2) : ℂ := inputProfile a (shellParameter x)

def outputComplex (a : InputCoeff) (x : Point2) : ℂ := outputProfile a (shellParameter x)

def pairComplex (a₁ a₂ : InputCoeff) (x : Point2) : ℂ := inputComplex a₁ x + outputComplex a₂ x

def pairReal (a₁ a₂ : InputCoeff) (x : Point2) : ℝ := (pairComplex a₁ a₂ x).re

def pairProfile (a₁ a₂ : InputCoeff) (s : ℝ) : ℝ := (inputProfile a₁ s + outputProfile a₂ s).re

theorem pairReal_eq_profile (a₁ a₂ : InputCoeff) (x : Point2) :
    pairReal a₁ a₂ x = pairProfile a₁ a₂ (shellParameter x) := rfl

theorem pairReal_eq_of_shellParameter_eq (a₁ a₂ : InputCoeff) {x y : Point2}
    (h : shellParameter x = shellParameter y) : pairReal a₁ a₂ x = pairReal a₁ a₂ y := by
  rw [pairReal_eq_profile, pairReal_eq_profile, h]

theorem pairReal_radial (a₁ a₂ : InputCoeff) (x y : Point2) (hxy : ‖x‖ = ‖y‖) :
    pairReal a₁ a₂ x = pairReal a₁ a₂ y := by
  exact pairReal_eq_of_shellParameter_eq _ _ (by simp only [shellParameter, hxy])

theorem phaseFunction_hasDerivAt (s : ℂ) :
    HasDerivAt phaseFunction (phaseFunction s * frequencyFunction) s := by
  simp_rw [show phaseFunction = _ from funext phaseFunction_exp]
  exact hasDerivAt_exp_smul_const frequencyFunction s

theorem transformedFunction_hasDerivAt (k v : ℝ) (hk : 0 < k) (s : ℂ) :
    HasDerivAt (transformedFunction k v hk)
      (transformedFunction k v hk s * zetaFunction k v hk) s := by
  unfold transformedFunction
  rw [mul_assoc]
  exact (hasDerivAt_exp_smul_const _ _).const_mul _

def inputProfileDeriv (a : InputCoeff) (s : ℂ) : ℂ :=
  exp (-(Real.pi:ℂ)*HDamp*s) *
    (finiteSpectral a.1 (phaseFunction s * frequencyFunction) -
      Real.pi * HDamp * finiteSpectral a.1 (phaseFunction s)) +
  exp (-(Real.pi:ℂ)*hDamp*s) *
    (tailSpectral a.2 (phaseFunction s * frequencyFunction) -
      Real.pi * hDamp * tailSpectral a.2 (phaseFunction s))

def outputProfileDeriv (a : InputCoeff) (s : ℂ) : ℂ :=
  exp (-(Real.pi:ℂ)*hDamp*s) *
    (finiteSpectral a.1 (transformedFunction HDamp hDamp HDamp_pos s *
        zetaFunction HDamp hDamp HDamp_pos) +
      tailSpectral a.2 (transformedFunction hDamp hDamp hDamp_pos s *
        zetaFunction hDamp hDamp hDamp_pos) -
      Real.pi * hDamp * transformedInput a s)

private theorem damped_deriv (k : ℝ) {f : ℂ → ℂ} {s d : ℂ} (hd : HasDerivAt f d s) :
    HasDerivAt (fun z => exp (-(Real.pi:ℂ)*k*z) * f z)
      (exp (-(Real.pi:ℂ)*k*s) * (d - Real.pi * k * f s)) s := by
  refine ((((hasDerivAt_id' s).const_mul (-(Real.pi:ℂ)*k)).cexp).mul hd).congr_deriv ?_
  ring

private theorem spectral_deriv (T : SpectralMap) {f : ℂ → C(Spectrum,ℂ)}
    {s : ℂ} {d : C(Spectrum,ℂ)} (hd : HasDerivAt f d s) :
    HasDerivAt (fun z => T (f z)) (T d) s :=
  T.hasFDerivAt.comp_hasDerivAt s hd

theorem inputProfile_hasDerivAt (a : InputCoeff) (s : ℂ) :
    HasDerivAt (inputProfile a) (inputProfileDeriv a s) s :=
  (damped_deriv HDamp (spectral_deriv (finiteSpectral a.1) (phaseFunction_hasDerivAt s))).add
    (damped_deriv hDamp (spectral_deriv (tailSpectral a.2) (phaseFunction_hasDerivAt s)))

theorem outputProfile_hasDerivAt (a : InputCoeff) (s : ℂ) :
    HasDerivAt (outputProfile a) (outputProfileDeriv a s) s :=
  damped_deriv hDamp ((spectral_deriv (finiteSpectral a.1)
    (transformedFunction_hasDerivAt HDamp hDamp HDamp_pos s)).add
      (spectral_deriv (tailSpectral a.2) (transformedFunction_hasDerivAt hDamp hDamp hDamp_pos s)))

theorem pairProfile_hasDerivAt (a₁ a₂ : InputCoeff) (s : ℝ) :
    HasDerivAt (pairProfile a₁ a₂) (inputProfileDeriv a₁ s + outputProfileDeriv a₂ s).re s :=
  ((inputProfile_hasDerivAt a₁ s).add (outputProfile_hasDerivAt a₂ s)).real_of_complex

theorem pairProfile_deriv (a₁ a₂ : InputCoeff) (s : ℝ) :
    deriv (pairProfile a₁ a₂) s = (inputProfileDeriv a₁ s + outputProfileDeriv a₂ s).re :=
  (pairProfile_hasDerivAt a₁ a₂ s).deriv

theorem pairProfile_differentiable (a₁ a₂ : InputCoeff) :
    Differentiable ℝ (pairProfile a₁ a₂) :=
  fun s => (pairProfile_hasDerivAt a₁ a₂ s).differentiableAt

theorem pairProfile_smooth (a₁ a₂ : InputCoeff) {n : WithTop ℕ∞} :
    ContDiff ℝ n (pairProfile a₁ a₂) := by
  have h : Differentiable ℂ (fun z => inputProfile a₁ z + outputProfile a₂ z) :=
    fun z => ((inputProfile_hasDerivAt a₁ z).add (outputProfile_hasDerivAt a₂ z)).differentiableAt
  exact Complex.reCLM.contDiff.comp
    ((h.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

theorem continuous_inputComplex (a : InputCoeff) : Continuous (inputComplex a) :=
  (show Differentiable ℂ (inputProfile a) from
    fun s => (inputProfile_hasDerivAt a s).differentiableAt).continuous.comp
      (show Continuous (fun x : Point2 => (shellParameter x:ℂ)) by unfold shellParameter; fun_prop)

theorem continuous_outputComplex (a : InputCoeff) : Continuous (outputComplex a) :=
  (show Differentiable ℂ (outputProfile a) from
    fun s => (outputProfile_hasDerivAt a s).differentiableAt).continuous.comp
      (show Continuous (fun x : Point2 => (shellParameter x:ℂ)) by unfold shellParameter; fun_prop)

/-! ## Uniform Gaussian decay on the full frequency interval -/

theorem shellParameter_nonneg (x : Point2) : 0 ≤ shellParameter x := by
  unfold shellParameter
  positivity

theorem transformed_rate (t : Spectrum) {k : ℝ} (hk : k = HDamp ∨ k = hDamp) :
    hDamp ≤ k * Xwave k t.val := by
  have hl := t.property.1
  have hr := t.property.2
  have ht : t.val ^ 2 ≤ 25 / 36 := by nlinarith
  have hp : 0 < k := by rcases hk with rfl|rfl; exact HDamp_pos; exact hDamp_pos
  rw [Xwave, ← mul_div_assoc, le_div_iff₀ (waveDen_pos hp _)]
  rcases hk with rfl|rfl <;> unfold waveDen <;> norm_num [HDamp,hDamp] <;> linarith

theorem transformedFunction_bound {k : ℝ} (hk : 0 < k) (h : k = HDamp ∨ k = hDamp)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖transformedFunction k hDamp hk s‖ ≤ ‖lambdaFunction k hk‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  rw [transformedFunction_apply, transformedWave, norm_mul]
  have he : ‖exp (I * Real.pi * zeta k hDamp t.val * s)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hx := sub_nonneg.mpr (transformed_rate t h)
    simp [zeta, Complex.mul_re, Complex.mul_im]
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hx) hs]
  exact (mul_le_of_le_one_right (norm_nonneg _) he).trans ((lambdaFunction k hk).norm_coe_le_norm t)

def inputBound (a : InputCoeff) : ℝ := ‖finiteSpectral a.1‖ + ‖tailSpectral a.2‖

def outputBound (a : InputCoeff) : ℝ :=
  ‖finiteSpectral a.1‖ * ‖lambdaFunction HDamp HDamp_pos‖ +
    ‖tailSpectral a.2‖ * ‖lambdaFunction hDamp hDamp_pos‖

theorem inputComplex_bound (a : InputCoeff) (x : Point2) :
    ‖inputComplex a x‖ ≤ inputBound a * gaussian hDamp x := by
  have he : gaussian HDamp x ≤ gaussian hDamp x := by
    unfold gaussian
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left
      (by norm_num [HDamp,hDamp] : hDamp ≤ HDamp) (by linarith [Real.pi_pos]))
      (shellParameter_nonneg x)
  have hi : inputComplex a x = finiteSpectral a.1 (atomFunction HDamp x) +
      tailSpectral a.2 (atomFunction hDamp x) := by
    simp only [inputComplex,inputProfile,atomFunction,map_smul,smul_eq_mul]
  rw [hi,inputBound,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((finiteSpectral a.1).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((atomFunction_bound _ _).trans he) (norm_nonneg (finiteSpectral a.1)))
  · exact ((tailSpectral a.2).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (atomFunction_bound _ _) (norm_nonneg (tailSpectral a.2)))

theorem outputComplex_bound (a : InputCoeff) (x : Point2) :
    ‖outputComplex a x‖ ≤ outputBound a * gaussian hDamp x := by
  have hs := shellParameter_nonneg x
  rw [outputComplex, outputProfile, norm_mul, Complex.norm_exp, mul_comm]
  have he : (-(Real.pi:ℂ) * hDamp * shellParameter x).re =
      -Real.pi * hDamp * shellParameter x := by simp
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  unfold transformedInput outputBound
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((finiteSpectral a.1).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (transformedFunction_bound HDamp_pos (Or.inl rfl) hs) (norm_nonneg (finiteSpectral a.1)))
  · exact ((tailSpectral a.2).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (transformedFunction_bound hDamp_pos (Or.inr rfl) hs) (norm_nonneg (tailSpectral a.2)))

theorem pairReal_bound (a₁ a₂ : InputCoeff) (x : Point2) :
    |pairReal a₁ a₂ x| ≤ (inputBound a₁ + outputBound a₂) * gaussian hDamp x := by
  rw [add_mul]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
    (add_le_add (inputComplex_bound a₁ x) (outputComplex_bound a₂ x)))

theorem inputComplex_integrable (a : InputCoeff) : Integrable (inputComplex a) :=
  ((integrable_gaussian hDamp_pos).const_mul (inputBound a)).mono'
    (continuous_inputComplex a).aestronglyMeasurable (ae_of_all _ (inputComplex_bound a))

theorem outputComplex_integrable (a : InputCoeff) : Integrable (outputComplex a) :=
  ((integrable_gaussian hDamp_pos).const_mul (outputBound a)).mono'
    (continuous_outputComplex a).aestronglyMeasurable (ae_of_all _ (outputComplex_bound a))

theorem pairComplex_integrable (a₁ a₂ : InputCoeff) : Integrable (pairComplex a₁ a₂) :=
  (inputComplex_integrable a₁).add (outputComplex_integrable a₂)

theorem pairReal_integrable (a₁ a₂ : InputCoeff) : Integrable (pairReal a₁ a₂) :=
  (pairComplex_integrable a₁ a₂).re

/-! ## Conjugation and inversion -/

lemma P_conj (s : ℂ) : conj (P_complex s) = P_complex (conj s) := by
  simp only [P_complex,sineFactor,map_prod,map_pow,map_mul,← Complex.sin_conj,map_sub,
    Complex.conj_ofReal,map_ofNat,map_intCast]

lemma dslope_conj_real {f : ℂ → ℂ} (hf : ∀ s, conj (f s) = f (conj s))
    (r : ℝ) (s : ℂ) : conj (dslope f (r:ℂ) s) = dslope f (r:ℂ) (conj s) := by
  have he : conj ∘ f ∘ conj = f := by
    ext z
    simp only [Function.comp_apply,hf,RCLike.conj_conj]
  have hd := congrFun (deriv_conj_conj (f := f)) (r:ℂ)
  rw [he] at hd
  simp only [Function.comp_apply,Complex.conj_ofReal] at hd
  by_cases hs : s = (r:ℂ)
  · subst s
    simpa only [Complex.conj_ofReal,dslope_same] using hd.symm
  · have hc : conj s ≠ (r:ℂ) := by
      intro h; apply hs
      have hh := congrArg conj h
      simpa using hh
    rw [dslope_of_ne _ hs,dslope_of_ne _ hc]
    simp only [slope_def_field,map_div₀,map_sub,hf,Complex.conj_ofReal]

lemma rawTailD_conj (n : Node) (s : ℂ) : conj (rawTailD n s) = rawTailD n (conj s) := by
  simpa only [rawTailD,Complex.ofReal_intCast] using dslope_conj_real P_conj (n.val:ℝ) s

lemma rawTailC_conj (n : Node) (s : ℂ) : conj (rawTailC n s) = rawTailC n (conj s) := by
  simpa only [rawTailC,Complex.ofReal_intCast] using dslope_conj_real (rawTailD_conj n) (n.val:ℝ) s

lemma rawA_conj (j : ℤ) (s : ℂ) : conj (rawA j s) = rawA j (conj s) := by
  simp only [rawA,sineFactor,map_prod,map_pow,map_mul,← Complex.sin_conj,map_sub,
    Complex.conj_ofReal,map_ofNat,map_intCast]

lemma rawB_conj (j : ℤ) (s : ℂ) : conj (rawB j s) = rawB j (conj s) := by
  simp only [rawB,sineFactor,map_prod,map_pow,map_mul,← Complex.sin_conj,← Complex.cos_conj,map_sub,
    Complex.conj_ofReal,map_ofNat,map_intCast]

lemma fourier_conj_even (f : Point2 → ℂ) (hre : ∀ x, conj (f x) = f x)
    (hev : ∀ x, f (-x) = f x) (w : Point2) : conj (𝓕 f w) = 𝓕 f w := by
  have he : (fun x => f (-x)) = f := funext hev
  have hi : conj (𝓕 f w) = 𝓕⁻ f w := by
    simp only [Real.fourier_eq',Real.fourierInv_eq',smul_eq_mul,← integral_conj]
    apply integral_congr_ae
    filter_upwards [] with x
    simp [← Complex.exp_conj,hre,map_ofNat]
  rw [hi,Real.fourierInv_eq_fourier_comp_neg,he]

theorem phase_conj_neg (s t : ℝ) :
    conj (exp (I * Real.pi * (t:ℂ) * s)) = exp (I * Real.pi * (↑(-t):ℂ) * s) := by
  rw [← Complex.exp_conj]
  simp

theorem finiteSpectral_conj (u : FiniteSpace) (s : ℂ) :
    conj (finiteSpectral u (phaseFunction s)) = finiteSpectral u (phaseFunction (conj s)) := by
  simp only [finiteSpectral_phase, finiteC, finiteD, map_add, map_mul, map_sum, map_div₀,
    map_sub, Complex.conj_ofReal, rawA_conj, rawB_conj]

theorem tailSpectral_conj (w : TailSpace) (s : ℂ) :
    conj (tailSpectral w (phaseFunction s)) = tailSpectral w (phaseFunction (conj s)) := by
  simp only [tailSpectral_phase, cBasis, dBasis, Complex.conj_tsum, map_mul, apply_ite conj,
    map_div₀, map_sub, Complex.conj_ofReal, rawTailC_conj, rawTailD_conj]

theorem inputComplex_real (a : InputCoeff) (x : Point2) :
    conj (inputComplex a x) = inputComplex a x := by
  simp only [inputComplex,inputProfile,map_add,map_mul,← Complex.exp_conj,map_neg,
    Complex.conj_ofReal,finiteSpectral_conj,tailSpectral_conj]

theorem inputComplex_even (a : InputCoeff) (x : Point2) :
    inputComplex a (-x) = inputComplex a x := by simp [inputComplex,shellParameter]

theorem outputComplex_even (a : InputCoeff) (x : Point2) :
    outputComplex a (-x) = outputComplex a x := by simp [outputComplex,shellParameter]

theorem integrable_spectral (T : SpectralMap) {k : ℝ} (hk : 0 < k) :
    Integrable (fun x => exp (-(Real.pi:ℂ)*k*shellParameter x) * T (phaseFunction (shellParameter x))) := by
  simpa only [atomFunction, map_smul, smul_eq_mul, Function.comp_def] using
    T.integrable_comp (integrable_atomFunction hk)

private theorem fourier_sum {f g : Point2 → ℂ} (hf : Integrable f) (hg : Integrable g)
    (w : Point2) : 𝓕 (fun x => f x + g x) w = 𝓕 f w + 𝓕 g w := by
  simp only [Real.fourier_eq, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff w).mpr hf)
    ((Real.fourierIntegral_convergent_iff w).mpr hg)

theorem fourier_inputComplex (a : InputCoeff) : 𝓕 (inputComplex a) = outputComplex a := by
  funext w
  exact (fourier_sum (integrable_spectral (finiteSpectral a.1) HDamp_pos)
    (integrable_spectral (tailSpectral a.2) hDamp_pos) w).trans (by
      rw [fourier_spectral _ HDamp_pos hDamp, fourier_spectral _ hDamp_pos hDamp,
        outputComplex, outputProfile, transformedInput, mul_add])

theorem outputComplex_real (a : InputCoeff) (x : Point2) :
    conj (outputComplex a x) = outputComplex a x := by
  rw [← fourier_inputComplex]
  exact fourier_conj_even _ (inputComplex_real a) (inputComplex_even a) x

theorem fourier_outputComplex (a : InputCoeff) : 𝓕 (outputComplex a) = inputComplex a := by
  have h := (continuous_inputComplex a).fourierInv_fourier_eq (inputComplex_integrable a)
    (by rw [fourier_inputComplex]; exact outputComplex_integrable a)
  rwa [fourier_inputComplex, Real.fourierInv_eq_fourier_comp_neg,
    show (fun x => outputComplex a (-x)) = outputComplex a from funext (outputComplex_even a)] at h

theorem pairComplex_eq_ofReal (a₁ a₂ : InputCoeff) (x : Point2) :
    pairComplex a₁ a₂ x = (pairReal a₁ a₂ x:ℂ) := by
  apply (Complex.conj_eq_iff_re.mp _).symm
  rw [pairComplex, map_add, inputComplex_real, outputComplex_real]

theorem fourier_pairComplex (a₁ a₂ : InputCoeff) : 𝓕 (pairComplex a₁ a₂) = pairComplex a₂ a₁ := by
  funext w
  exact (fourier_sum (inputComplex_integrable a₁) (outputComplex_integrable a₂) w).trans (by
    rw [fourier_inputComplex, fourier_outputComplex, add_comm]; rfl)

theorem pairReal_cosine_inversion (a₁ a₂ : InputCoeff) (u : Point2) :
    pairReal a₁ a₂ u = ∫ ξ, pairReal a₂ a₁ ξ * Real.cos (2 * Real.pi * inner ℝ u ξ) := by
  change (pairComplex a₁ a₂ u).re = _
  rw [← fourier_pairComplex a₂ a₁, Real.fourier_eq]
  refine (integral_re ((Real.fourierIntegral_convergent_iff u).mpr
    (pairComplex_integrable a₂ a₁))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [] with ξ
  change (_ : ℂ).re = _
  simp only [pairComplex_eq_ofReal, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, mul_neg, Real.cos_neg]
  rw [real_inner_comm, mul_comm]

end LJMod36Spectral
