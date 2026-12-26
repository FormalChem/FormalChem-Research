module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36Spectral.Part2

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

open GaussianFourier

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

theorem damped_deriv (k : ℝ) {f : ℂ → ℂ} {s d : ℂ} (hd : HasDerivAt f d s) :
    HasDerivAt (fun z => exp (-(Real.pi:ℂ)*k*z) * f z)
      (exp (-(Real.pi:ℂ)*k*s) * (d - Real.pi * k * f s)) s := by
  refine ((((hasDerivAt_id' s).const_mul (-(Real.pi:ℂ)*k)).cexp).mul hd).congr_deriv ?_
  ring

theorem spectral_deriv (T : SpectralMap) {f : ℂ → C(Spectrum,ℂ)}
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

theorem fourier_sum {f g : Point2 → ℂ} (hf : Integrable f) (hg : Integrable g)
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
end
