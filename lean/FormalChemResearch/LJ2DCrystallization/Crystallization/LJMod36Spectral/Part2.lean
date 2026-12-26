module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36Spectral.Part1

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

theorem normalize_jet {A B : ℂ → ℂ} {q d z : ℂ} (hq : q ≠ 0)
    (ha : A z = q) (hb : B z = 0) (ha' : HasDerivAt A (q*d) z) (hb' : HasDerivAt B q z) :
    (A z - d * B z) / q = 1 ∧ HasDerivAt (fun s => (A s - d * B s) / q) 0 z ∧
    B z / q = 0 ∧ HasDerivAt (fun s => B s / q) 1 z := by
  refine ⟨by simp [ha,hb,hq], ?_, by simp [hb], ?_⟩
  · simpa only [mul_comm d q, sub_self, zero_div] using!
      (ha'.sub (hb'.const_mul d)).div_const q
  · simpa only [div_self hq] using hb'.div_const q

theorem normalize_zero {A B : ℂ → ℂ} (q d : ℂ) {z : ℂ}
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

theorem periodic_jet {f : ℂ → ℂ} (hf : Function.Periodic f 36) (m : ℤ) {d : ℂ}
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

def sincC := dslope Complex.sin 0

theorem sincC_diff : Differentiable ℂ sincC := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    Complex.differentiable_sin.differentiableOn

theorem sincC_zero : sincC 0 = 1 := by
  rw [sincC, dslope_same, (Complex.hasDerivAt_sin 0).deriv, Complex.cos_zero]

theorem sincC_deriv : HasDerivAt sincC 0 0 := by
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

theorem spectral_smul_bound (z : ℂ) (T : SpectralMap) :
    ‖z • T‖ ≤ ‖z‖ * ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖z * T f‖ ≤ _
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (T.le_opNorm f) (norm_nonneg _)

theorem spectral_add_le (A B : SpectralMap) :
    ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B

theorem spectral_sub_le (A B : SpectralMap) :
    ‖A - B‖ ≤ ‖A‖ + ‖B‖ := norm_sub_le A B

theorem spectral_sum_le (v : Fin 10 → SpectralMap) :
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

theorem l1_series {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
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

end LJMod36Spectral
end
