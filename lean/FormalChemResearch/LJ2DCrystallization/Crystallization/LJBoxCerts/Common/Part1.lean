module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBochnerKernel
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36AtomicCert
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJ2DAnalyticBridgeAndUniqueness
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJA2ThetaPoisson
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36Spectral
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJPeriodicUniquenessBridge
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJKernelIV
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJEwaldSpectral
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36Operators

@[expose] public section




set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open Filter Set MeasureTheory LJKernelIV LJMod36AtomicCert LJMod36Spectral LJEwaldConstants
open LJA2ThetaPoisson hiding bGeom bGeom_pos
open scoped Topology ComplexConjugate

namespace LJBoxCerts

/-! The real part permits pairing opposite frequencies *after* taking the
finite linear combination. No symmetry of the interval endpoints is needed. -/

noncomputable section

/-- The operator uses rawA at zero and rawA/rawB pairs at the ten finite nodes. -/

abbrev rawSpec := LJMod36Operators.fSpec
abbrev rawKind := LJMod36Operators.fKind
abbrev rawResidue := LJMod36Operators.residue
abbrev rawWaves := LJMod36Operators.fWaves

def rawPairProfile (a b : FiniteSpace) (s : ℝ) :=
  (Complex.exp (-(Real.pi:ℂ)*HDamp*s) * rawSpec a (phaseFunction s) +
    Complex.exp (-(Real.pi:ℂ)*hDamp*s) *
      rawSpec b (transformedFunction HDamp hDamp HDamp_pos s)).re

def F_ref (a b : FiniteSpace) (c d s : ℝ) :=
  rawPairProfile a b s + Real.exp (-Real.pi * hDamp * s) *
    (c * (spectralPCLM (phaseFunction s)).re +
      d * (spectralPCLM (transformedFunction hDamp hDamp hDamp_pos s)).re)

def F1_ref (a b : FiniteSpace) := F_ref a b (-C_abs) C_abs
def F2_ref (a b : FiniteSpace) := F_ref b a C_abs (-C_abs)

def finiteCoeff (a : FiniteSpace) (j : Fin 31) : ℂ :=
  ∑ i : Fin 21, (a i : ℂ) * rawWaves i j

theorem finiteCoeff_apply (a : FiniteSpace) (f : C(Spectrum, ℂ)) :
    rawSpec a f = ∑ j, finiteCoeff a j * f ⟨freq j, freq_mem j⟩ := by
  open ContinuousLinearMap in
    simp only [rawSpec, LJMod36Operators.fSpec_apply, LJMod36Operators.fColumn,
      finiteCoeff, rawWaves, sum_apply, smul_apply, smul_eq_mul,
      atomSpectral_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

def tFreq (j : Fin 16) : ℝ := j.val / 18

def negativeIndex (j : Fin 16) : Fin 31 := ⟨15 - j.val, by omega⟩

def freqEquiv : (Fin 16 ⊕ Fin 15) ≃ Fin 31 where
  toFun := Sum.elim positiveIndex (fun i => negativeIndex i.succ)
  invFun j := if h : 15 ≤ j.val then .inl ⟨j.val-15, by omega⟩
    else .inr ⟨14-j.val, by omega⟩
  left_inv := by decide
  right_inv := by decide

def foldCoeff (v : Fin 31 → ℂ) (j : Fin 16) :=
  if j = 0 then v (positiveIndex j) else v (positiveIndex j) + conj (v (negativeIndex j))

def alpha (a : FiniteSpace) := foldCoeff (finiteCoeff a)
def barrierCoeff (c : ℝ) (j : Fin 16) := (c : ℂ) * foldCoeff fourierCoeff j

theorem fold_real (v : Fin 31 → ℂ) (f : ℝ → ℂ)
    (hf : ∀ t, f (-t) = conj (f t)) :
    (∑ j, v j * f (freq j)).re = ∑ j, (foldCoeff v j * f (tFreq j)).re := by
  have hp (j : Fin 16) : freq (positiveIndex j) = tFreq j := by
    simp [freq, positiveIndex, tFreq]
  have hn (j : Fin 16) : freq (negativeIndex j) = -tFreq j := by
    have h : j.val ≤ 15 := by omega
    simp only [freq, negativeIndex, Nat.cast_sub h, tFreq]
    push_cast
    ring
  rw [← Equiv.sum_comp freqEquiv (fun j => v j * f (freq j)), Fintype.sum_sum_type]
  simp only [freqEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hp, hn, hf,
    Complex.add_re, Complex.re_sum]
  rw [Fin.sum_univ_succ (n := 15), add_assoc, ← Finset.sum_add_distrib,
    Fin.sum_univ_succ (n := 15) (fun j => (foldCoeff v j * f (tFreq j)).re)]
  simp [foldCoeff, add_mul, Complex.mul_re]

/-- The Boolean selects the Fourier-transformed wave when true. -/
def rate (k : ℝ) (out : Bool) (t : ℝ) : ℂ :=
  if out then Complex.I * Real.pi * zeta k hDamp t
  else ((Real.pi * (hDamp - k) : ℝ) : ℂ) + Complex.I * Real.pi * t

def factor (k : ℝ) (out : Bool) (t : ℝ) : ℂ := if out then lambda k t else 1

def carrier (k : ℝ) (out : Bool) (s t : ℝ) : ℂ :=
  factor k out t * Complex.exp (rate k out t * s)

theorem carrier_neg (k : ℝ) (out : Bool) (s t : ℝ) :
    carrier k out s (-t) = conj (carrier k out s t) := by
  have he : Xwave k (-t) = Xwave k t := by simp [Xwave, waveDen]
  cases out <;> simp [carrier, factor, rate, lambda, zeta, he, waveDen, ← Complex.exp_conj]
  ring_nf; simp

def modeJet (v : Fin 16 → ℂ) (k : ℝ) (out : Bool) (n : ℕ) (s : ℝ) : ℝ :=
  ∑ j, (v j * rate k out (tFreq j) ^ n * carrier k out s (tFreq j)).re

def atomicJet (a b : FiniteSpace) (c d : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  modeJet (alpha a) HDamp false n s + modeJet (alpha b) HDamp true n s +
    (modeJet (barrierCoeff c) hDamp false n s + modeJet (barrierCoeff d) hDamp true n s)

def atomicR (a b : FiniteSpace) := atomicJet a b (-C_abs) C_abs
def atomicH (a b : FiniteSpace) := atomicJet b a C_abs (-C_abs)

theorem fold_carrier (v : Fin 31 → ℂ) (k : ℝ) (out : Bool) (s : ℝ) :
    (∑ j, v j * carrier k out s (freq j)).re = modeJet (foldCoeff v) k out 0 s := by
  simpa [modeJet] using fold_real v _ (carrier_neg k out s)

theorem weighted_finite (a b : FiniteSpace) (s : ℝ) :
    shellWeight s * rawPairProfile a b s =
      modeJet (alpha a) HDamp false 0 s + modeJet (alpha b) HDamp true 0 s := by
  have hin (t : ℝ) :
      (shellWeight s : ℂ) * Complex.exp (-(Real.pi:ℂ)*HDamp*s) *
        Complex.exp (Complex.I * Real.pi * t * s) = carrier HDamp false s t := by
    simp only [carrier, factor, rate, Bool.false_eq_true, ite_false, one_mul, shellWeight,
      Complex.ofReal_exp, ← Complex.exp_add, hDamp]
    push_cast
    congr 1
    ring
  have hout : (shellWeight s : ℂ) * Complex.exp (-(Real.pi:ℂ)*hDamp*s) = 1 := by
    rw [shellWeight, Complex.ofReal_exp, ← Complex.exp_add]
    change Complex.exp (↑(Real.pi * hDamp * s) + _) = 1
    push_cast
    rw [show (Real.pi:ℂ) * hDamp * s + -Real.pi * hDamp * s = 0 by ring,
      Complex.exp_zero]
  rw [rawPairProfile, ← Complex.re_ofReal_mul, alpha, alpha, ← fold_carrier, ← fold_carrier,
    ← Complex.add_re]
  congr 1
  simp only [mul_add, ← mul_assoc, hout, one_mul, finiteCoeff_apply, Finset.mul_sum,
    transformedFunction_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ * Complex.exp (Complex.I * Real.pi * (freq j) * s) = _
  rw [← hin]
  ring

theorem weighted_barrier (c : ℝ) (out : Bool) (s : ℝ) :
    c * (∑ j, fourierCoeff j * carrier hDamp out s (freq j)).re =
      modeJet (barrierCoeff c) hDamp out 0 s := by
  rw [fold_carrier]
  simp only [modeJet, barrierCoeff, Finset.mul_sum, mul_assoc, Complex.re_ofReal_mul]

theorem F_ref_compressed (a b : FiniteSpace) (c d s : ℝ) :
    shellWeight s * F_ref a b c d s = atomicJet a b c d 0 s := by
  have he : shellWeight s * Real.exp (-Real.pi * hDamp * s) = 1 := by
    change Real.exp (Real.pi * hDamp * s) * _ = _
    rw [← Real.exp_add, show Real.pi*hDamp*s + -Real.pi*hDamp*s = 0 by ring,
      Real.exp_zero]
  rw [F_ref, mul_add, weighted_finite, ← mul_assoc, he, one_mul, atomicJet,
    ← weighted_barrier, ← weighted_barrier, spectralPCLM_apply, spectralPCLM_apply]
  simp only [spectralP, transformedFunction_apply, transformedWave, carrier, factor, rate,
    Bool.false_eq_true, ite_false, ite_true, sub_self, mul_zero, Complex.ofReal_zero,
    zero_add, one_mul]
  rfl

theorem F1_ref_compressed (a b : FiniteSpace) (s : ℝ) :
    shellWeight s * F1_ref a b s = atomicR a b 0 s := F_ref_compressed _ _ _ _ _

theorem F2_ref_compressed (a b : FiniteSpace) (s : ℝ) :
    shellWeight s * F2_ref a b s = atomicH a b 0 s := F_ref_compressed _ _ _ _ _

theorem modeJet_hasDerivAt (v : Fin 16 → ℂ) (k : ℝ) (out : Bool) (n : ℕ) (s : ℝ) :
    HasDerivAt (modeJet v k out n) (modeJet v k out (n+1) s) s := by
  unfold modeJet
  apply HasDerivAt.fun_sum
  intro j _
  let z := rate k out (tFreq j)
  let l := factor k out (tFreq j)
  have h := ((((hasDerivAt_id' (s:ℂ)).const_mul z).cexp).const_mul l).const_mul
    (v j * z^n)
  convert h.real_of_complex using 1
  all_goals simp only [carrier, z, l, pow_succ, mul_one, mul_comm, mul_assoc, mul_left_comm]

theorem atomicJet_hasDerivAt (a b : FiniteSpace) (c d : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (atomicJet a b c d n) (atomicJet a b c d (n+1) s) s :=
  ((modeJet_hasDerivAt _ _ _ _ _).add (modeJet_hasDerivAt _ _ _ _ _)).add
    ((modeJet_hasDerivAt _ _ _ _ _).add (modeJet_hasDerivAt _ _ _ _ _))



/-! The scaled Laplace moments share a single exponential. -/
def vs : ℕ → ℝ → ℝ
  | 0, x => x⁻¹
  | n+1, x => (1 + ((n+1:ℕ):ℝ) * vs n x) / x

def vMix (i : ℕ) (x : ℝ) := CposVal * vs (5+i) x - CnegVal * vs (2+i) x
def wMix (i : ℕ) (x : ℝ) :=
  CposVal * scaledExpInt (6-i) x - CnegVal * scaledExpInt (3-i) x

abbrev Moments := ℕ → ℝ → ℝ

def ph := Real.pi * hDamp
def rawShort (m : Moments) (i : ℕ) (s : ℝ) :=
  Real.exp (-(cScale*s)) * m i (cScale*s)
def V_short_ref := rawShort vMix 0
def W_short_ref := rawShort wMix 0
def JR_ref (a b : FiniteSpace) (s : ℝ) := shellWeight s * (V_short_ref s - F1_ref a b s)
def JH_ref (a b : FiniteSpace) (s : ℝ) := shellWeight s * (W_short_ref s + F2_ref a b s)

def short (m : Moments) (i : ℕ) (s : ℝ) :=
  Real.exp ((ph-cScale)*s) * m i (cScale*s)
def shortD (m : Moments) (i : ℕ) (s : ℝ) :=
  ph * short m i s - cScale * short m (i+1) s
def shortDD (m : Moments) (s : ℝ) :=
  ph * shortD m 0 s - cScale * shortD m 1 s

theorem weighted_short (m : Moments) (i : ℕ) (s : ℝ) :
    shellWeight s * rawShort m i s = short m i s := by
  change Real.exp (ph*s) * _ = _
  rw [rawShort, ← mul_assoc, ← Real.exp_add, short, sub_mul, sub_eq_add_neg]

theorem JR_ref_eq (a b : FiniteSpace) :
    JR_ref a b = fun s => short vMix 0 s - atomicR a b 0 s := by
  ext s
  rw [JR_ref, mul_sub, V_short_ref, weighted_short, F1_ref_compressed]

theorem JH_ref_eq (a b : FiniteSpace) :
    JH_ref a b = fun s => short wMix 0 s + atomicH a b 0 s := by
  ext s
  rw [JH_ref, mul_add, W_short_ref, weighted_short, F2_ref_compressed]

theorem vs_hasDerivAt (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.exp (-t) * vs n t) (-(Real.exp (-x) * vs (n+1) x)) x := by
  have h : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
    (hasDerivAt_id' x).neg.exp
  induction n with
  | zero =>
    simp only [vs, ← div_eq_mul_inv]
    convert h.div (hasDerivAt_id' x) hx.ne' using 1
    push_cast
    field_simp
    ring
  | succ n ih =>
    have he (t : ℝ) : Real.exp (-t) * vs (n+1) t =
        (Real.exp (-t) + ((n+1:ℕ):ℝ) * (Real.exp (-t) * vs n t)) / t := by
      rw [vs]; ring
    simp_rw [he]
    convert (h.add (ih.const_mul ((n+1:ℕ):ℝ))).div (hasDerivAt_id' x) hx.ne' using 1
    simp only [vs, Pi.add_apply]
    push_cast
    field_simp
    ring

def Step (m : Moments) (i : ℕ) : Prop :=
  ∀ x : ℝ, 0 < x → HasDerivAt (fun t => Real.exp (-t) * m i t)
    (-(Real.exp (-x) * m (i+1) x)) x

theorem vStep (i : ℕ) : Step vMix i := by
  intro x hx
  convert ((vs_hasDerivAt (5+i) hx).const_mul CposVal).sub
    ((vs_hasDerivAt (2+i) hx).const_mul CnegVal) using 1
  · ext; simp only [vMix, Pi.sub_apply]; ring
  · simp only [vMix, ← Nat.add_assoc]; ring

theorem wStep (i : ℕ) (hi : i ≤ 1) : Step wMix i := by
  intro x hx
  convert ((hasDerivAt_unscaled (n := 6-i) (by omega) hx).const_mul CposVal).sub
    ((hasDerivAt_unscaled (n := 3-i) (by omega) hx).const_mul CnegVal) using 1
  · ext; simp only [wMix, Pi.sub_apply]; ring
  · simp only [wMix, Nat.sub_sub]; ring

theorem rawShort_hasDerivAt {m : Moments} {i : ℕ} (h : Step m i)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (rawShort m i) (-cScale * rawShort m (i+1) s) s := by
  convert (h _ (mul_pos cScale_pos hs)).comp s ((hasDerivAt_id' s).const_mul cScale) using 1
  · rfl
  · unfold rawShort; ring

theorem short_hasDerivAt {m : Moments} {i : ℕ} (h : Step m i)
    {s : ℝ} (hs : 0 < s) : HasDerivAt (short m i) (shortD m i s) s := by
  rw [show short m i = fun t => shellWeight t * rawShort m i t from
      funext fun t => (weighted_short _ _ t).symm]
  have hw : HasDerivAt shellWeight (shellWeight s * (ph * 1)) s :=
    ((hasDerivAt_id' s).const_mul ph).exp
  convert hw.mul (rawShort_hasDerivAt h hs) using 1
  rw [shortD, ← weighted_short, ← weighted_short]
  ring

theorem shortD_hasDerivAt {m : Moments} (h : Step m 0) (h' : Step m 1)
    {s : ℝ} (hs : 0 < s) : HasDerivAt (shortD m 0) (shortDD m s) s :=
  ((short_hasDerivAt h hs).const_mul ph).sub ((short_hasDerivAt h' hs).const_mul cScale)

theorem JR_ref_hasDerivAt (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (JR_ref a b) (shortD vMix 0 s - atomicR a b 1 s) s := by
  rw [JR_ref_eq]
  exact (short_hasDerivAt (vStep 0) hs).sub (atomicJet_hasDerivAt _ _ _ _ _ _)

theorem JH_ref_hasDerivAt (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (JH_ref a b) (shortD wMix 0 s + atomicH a b 1 s) s := by
  rw [JH_ref_eq]
  exact (short_hasDerivAt (wStep 0 (by decide)) hs).add (atomicJet_hasDerivAt _ _ _ _ _ _)

theorem JR_ref_deriv (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    deriv (JR_ref a b) s = shortD vMix 0 s - atomicR a b 1 s :=
  (JR_ref_hasDerivAt a b hs).deriv

theorem JH_ref_deriv (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    deriv (JH_ref a b) s = shortD wMix 0 s + atomicH a b 1 s :=
  (JH_ref_hasDerivAt a b hs).deriv

theorem JR_ref_deriv_hasDerivAt (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv (JR_ref a b)) (shortDD vMix s - atomicR a b 2 s) s := by
  apply ((shortD_hasDerivAt (vStep 0) (vStep 1) hs).sub
    (atomicJet_hasDerivAt a b (-C_abs) C_abs 1 s)).congr_of_eventuallyEq
  exact (lt_mem_nhds hs).mono fun _ ht => JR_ref_deriv a b ht

theorem JH_ref_deriv_hasDerivAt (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv (JH_ref a b)) (shortDD wMix s + atomicH a b 2 s) s := by
  apply ((shortD_hasDerivAt (wStep 0 (by decide)) (wStep 1 (by decide)) hs).add
    (atomicJet_hasDerivAt b a C_abs (-C_abs) 1 s)).congr_of_eventuallyEq
  exact (lt_mem_nhds hs).mono fun _ ht => JH_ref_deriv a b ht

theorem JR_ref_deriv2 (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    deriv (deriv (JR_ref a b)) s = shortDD vMix s - atomicR a b 2 s :=
  (JR_ref_deriv_hasDerivAt a b hs).deriv

theorem JH_ref_deriv2 (a b : FiniteSpace) {s : ℝ} (hs : 0 < s) :
    deriv (deriv (JH_ref a b)) s = shortDD wMix s + atomicH a b 2 s :=
  (JH_ref_deriv_hasDerivAt a b hs).deriv

theorem continuous_scaled {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (scaledExpInt n) (Ici 0) := by
  have hi : IntegrableOn (integrand n 0) (Ioi 0) := by
    by_contra h
    have hz : scaledExpInt n 0 = 0 := integral_undef h
    rw [scaledExpInt_zero hn] at hz
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    exact (div_pos zero_lt_one (by linarith : (0:ℝ) < n-1)).ne' hz
  apply continuousOn_of_dominated (F := integrand n) (bound := integrand n 0)
    (fun _ _ => Measurable.aestronglyMeasurable (by unfold integrand; fun_prop)) _ hi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have : 0 < u := hu
    unfold integrand
    fun_prop
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    have hx' : 0 ≤ x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integrand_bounds n x hu'.le).1]
    unfold integrand
    gcongr

theorem JH_ref_continuousOn (a b : FiniteSpace) :
    ContinuousOn (JH_ref a b) (Icc 0 (1/25)) := by
  rw [JH_ref_eq]
  have hc (n : ℕ) (hn : 2 ≤ n) :
      ContinuousOn (fun s => scaledExpInt n (cScale*s)) (Icc 0 (1/25)) :=
    (continuous_scaled hn).comp (continuousOn_const.mul continuousOn_id)
      (fun _ hs => mul_nonneg cScale_pos.le hs.1)
  refine ContinuousOn.add ?_ (continuousOn_of_forall_continuousAt fun s _ =>
    (atomicJet_hasDerivAt b a C_abs (-C_abs) 0 s).continuousAt)
  have he : ContinuousOn (fun s => Real.exp ((ph-cScale)*s)) (Icc 0 (1/25)) := by fun_prop
  exact he.mul (((continuousOn_const (c := CposVal)).mul (hc 6 (by decide))).sub
    ((continuousOn_const (c := CnegVal)).mul (hc 3 (by decide))))

end



/-! Compute the spectral coefficients once, independently of the radial boxes. -/
def residueIndex (i : Fin 21) : Fin 15 := ⟨(i.val + 1) / 2, by omega⟩

def rawWaveBox (i : Fin 21) (j : Fin 31) : CI :=
  let r := residueIndex i
  let d := finiteDWaveBox r j
  let x := if rawKind i = 0 then (finiteCWaveBox r j).add ((CI.ofReal (DBox r)).mul d)
    else d
  (CI.ofReal (QBox r)).mul x

theorem rawWaveBox_mem (i : Fin 21) (j : Fin 31) :
    (rawWaveBox i j).Mem (rawWaves i j) := by
  let r := residueIndex i
  have hr : rawResidue i = residue r :=
    (show ∀ k, rawResidue k = residue (residueIndex k) by decide) i
  have hm := residue_bounds (residue_mem r)
  have hq : (Q (residue r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Q_pos (residue_mem r)).ne'
  have hc : (Q (residue r) : ℂ) * (finiteCWave (residue r) j +
      D (residue r) * finiteDWave (residue r) j) = cCoefficient (residue r) j := by
    rw [finiteCWave, finiteDWave, Int.emod_eq_of_lt hm.1 hm.2]
    field_simp
    ring
  have hd : (Q (residue r) : ℂ) * finiteDWave (residue r) j = dCoefficient (residue r) j := by
    rw [finiteDWave, Int.emod_eq_of_lt hm.1 hm.2, mul_div_cancel₀ _ hq]
  unfold rawWaves LJMod36Operators.fWaves rawWaveBox
  unfold rawResidue at hr
  unfold rawKind
  rw [hr]
  split
  · rw [← hc]
    exact CI.mem_mul (CI.mem_ofReal (QBox_mem r)) (CI.mem_add (finiteCWaveBox_mem r j)
      (CI.mem_mul (CI.mem_ofReal (DBox_mem r)) (finiteDWaveBox_mem r j)))
  · rw [← hd]
    exact CI.mem_mul (CI.mem_ofReal (QBox_mem r)) (finiteDWaveBox_mem r j)

def finiteCoeffBox (v : Fin 21 → RI) (j : Fin 31) :=
  CI.sum fun i => (CI.ofReal (v i)).mul (rawWaveBox i j)

def foldCoeffBox (v : Fin 31 → CI) (j : Fin 16) :=
  if j = 0 then v (positiveIndex j) else (v (positiveIndex j)).add (v (negativeIndex j)).conj

theorem foldCoeffBox_mem {v : Fin 31 → CI} {u : Fin 31 → ℂ}
    (h : ∀ j, (v j).Mem (u j)) (j : Fin 16) :
    (foldCoeffBox v j).Mem (foldCoeff u j) := by
  unfold foldCoeffBox foldCoeff
  split
  · exact h _
  · exact CI.mem_add (h _) (CI.mem_conj (h _))

structure CollapsedCoeffsBox where
  c1Box : Fin 16 → CI
  c2Box : Fin 16 → CI
  d1Box : Fin 16 → CI
  d2Box : Fin 16 → CI

structure CollapsedCoeffsBox.Valid (B : CollapsedCoeffsBox) (a b : FiniteSpace) : Prop where
  c1 : ∀ j, (B.c1Box j).Mem (alpha a j)
  c2 : ∀ j, (B.c2Box j).Mem (alpha b j)
  d1 : ∀ j, (B.d1Box j).Mem (barrierCoeff (-C_abs) j)
  d2 : ∀ j, (B.d2Box j).Mem (barrierCoeff C_abs j)

def collapse (a1Box a2Box : Fin 21 → RI) : CollapsedCoeffsBox :=
  let c := RI.rat 116604 (10^6)
  ⟨foldCoeffBox (finiteCoeffBox a1Box), foldCoeffBox (finiteCoeffBox a2Box),
    fun j => (CI.ofReal c.neg).mul (foldCoeffBox fourierCoeffBox j),
    fun j => (CI.ofReal c).mul (foldCoeffBox fourierCoeffBox j)⟩

theorem collapse_valid {a1Box a2Box : Fin 21 → RI} {a b : FiniteSpace}
    (ha : ∀ i, (a1Box i).Mem (a i)) (hb : ∀ i, (a2Box i).Mem (b i)) :
    (collapse a1Box a2Box).Valid a b := by
  have h {v : Fin 21 → RI} {u : FiniteSpace} (hv : ∀ i, (v i).Mem (u i)) (j : Fin 31) :
      (finiteCoeffBox v j).Mem (finiteCoeff u j) :=
    CI.mem_sum fun i => CI.mem_mul (CI.mem_ofReal (hv i)) (rawWaveBox_mem i j)
  have hc : (RI.rat 116604 (10^6)).Mem C_abs := by
    convert RI.mem_rat 116604 (10^6) (by decide) using 1
    norm_num [C_abs]
  exact ⟨foldCoeffBox_mem (h ha), foldCoeffBox_mem (h hb),
    fun j => CI.mem_mul (CI.mem_ofReal (RI.mem_neg hc)) (foldCoeffBox_mem fourierCoeffBox_mem j),
    fun j => CI.mem_mul (CI.mem_ofReal hc) (foldCoeffBox_mem fourierCoeffBox_mem j)⟩



/-! Dyadic enclosures. Each endpoint gets its own doubling count.
The parameter steps is an upper bound on the search. If it is too small
we retain the coarser elementary bound 0 ≤ F_n(x) ≤ 1/x. -/
theorem abs_limit {a : RI} {x : ℝ} {n : ℕ} (hx : a.Mem x)
    (h : a.abs.hi ≤ n * scale) : |x| ≤ n := by
  apply (RI.abs_bound hx).trans
  rw [div_le_iff₀ scale_pos]
  exact_mod_cast h

theorem zero_mem : (RI.point 0).Mem 0 := by simpa using RI.mem_point 0
theorem one_mem : (RI.point 1).Mem 1 := by simpa using RI.mem_point 1

def hBox := RI.rat 17 50
def bigHBox := RI.rat 27 50
def phBox := piBox.mul hBox

theorem h_mem : hBox.Mem hDamp := by simpa [hBox, hDamp] using RI.mem_rat 17 50 (by decide)
theorem bigH_mem : bigHBox.Mem HDamp := by simpa [bigHBox, HDamp] using RI.mem_rat 27 50 (by decide)
theorem ph_mem : phBox.Mem ph := RI.mem_mul mem_piBox h_mem

def searchSteps (z : ℤ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if 100 * scale ≤ z then 0 else searchSteps (2*z) k + 1

abbrev Six := Fin 6 → RI

def quadCount (a : RI) : ℕ :=
  if a.hi ≤ 16*scale then 1 else if a.hi ≤ 32*scale then 2
  else if a.hi ≤ 64*scale then 4 else 8

theorem quadCount_bound {a : RI} {x : ℝ} (ha : a.Mem x) (hx : x ≤ 128) :
    0 < quadCount a ∧ x ≤ 16 * (quadCount a : ℝ) := by
  have lim (n : ℕ) (h : a.hi ≤ n * scale) : x ≤ n :=
    (RI.le_upper ha).trans ((div_le_iff₀ scale_pos).mpr (by exact_mod_cast h))
  unfold quadCount
  split
  · rename_i h
    simpa using lim 16 h
  split
  · rename_i h
    norm_num
    exact_mod_cast lim 32 h
  split
  · rename_i h
    norm_num
    exact_mod_cast lim 64 h
  · norm_num
    exact hx

def quadNext (a e : RI) (n : ℕ) (q : RI) : RI :=
  (((RI.point 1).sub (e.divNat (2^n))).sub (a.mul q)).divNat n

def quadAll6 (a e : RI) : Six :=
  let q0 := baseQuad (quadCount a) a
  let q1 := quadNext a e 1 q0
  let q2 := quadNext a e 2 q1
  let q3 := quadNext a e 3 q2
  let q4 := quadNext a e 4 q3
  let q5 := quadNext a e 5 q4
  ![q0, q1, q2, q3, q4, q5]

theorem quadAll6_eq (a : RI) (j : Fin 6) :
    quadAll6 a (expBox a.neg) j = quadBox (j.val+1) (quadCount a) a := by
  fin_cases j <;> rfl

/-- All six orders share the exponential, the finite quadrature and the
doubled argument. Index zero represents order one. -/
def scaledPositiveAll6 : ℕ → RI → Six
  | 0, a => fun j => asymBox (a.imax (RI.point 100)) (j.val+1) 94
  | k+1, a =>
    let e := expBox a.neg
    let q := quadAll6 a e
    let f := scaledPositiveAll6 k (a.add a)
    fun j => (q j).add ((e.mul (f j)).divNat (2^j.val))

theorem scaledPositiveAll6_mem (steps : ℕ) {a : RI} {x : ℝ}
    (ha : a.Mem x) (hx : 0 < x) (hl : 100 ≤ 2^steps*x)
    (hu : steps = 0 ∨ 2^steps*x ≤ 200) (j : Fin 6) :
    (scaledPositiveAll6 steps a j).Mem (scaledExpInt (j.val+1) x) := by
  induction steps generalizing a x with
  | zero =>
    simp only [pow_zero, one_mul] at hl
    have hm := RI.mem_max ha (RI.mem_point 100)
    rw [Int.cast_ofNat, max_eq_left hl] at hm
    exact mem_asymBox hm (lt_of_lt_of_le (by decide +kernel : 0 < (RI.point 100).lo)
      (le_max_right _ _)) _ _
  | succ k ih =>
    have hu' := hu.resolve_left (Nat.succ_ne_zero k)
    rw [pow_succ, mul_assoc] at hu' hl
    have h₀ : x ≤ 128 := by
      have : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
      nlinarith
    have hh := RI.mem_add ha ha
    rw [← two_mul] at hh
    have htail := ih hh (by positivity) hl (.inr hu')
    obtain ⟨hN,hm⟩ := quadCount_bound ha h₀
    have hq := mem_quadBox ha hx (Nat.succ_pos j.val) hN hm h₀
    have he := mem_expBox (RI.mem_neg ha) 10 (by rw [abs_neg, abs_of_pos hx]; norm_num; exact h₀)
    rw [scaledExpInt_doubling _ hx, scaledPositiveAll6]
    dsimp only
    rw [quadAll6_eq]
    apply RI.mem_add hq
    convert RI.mem_divNat (RI.mem_mul he htail) (by positivity : 0 < 2^j.val) using 1
    rw [show (1:ℤ) - ((j.val+1:ℕ):ℤ) = -(j.val:ℤ) by omega, zpow_neg,
      zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul, mul_assoc]

/-- A narrow interval can enclose *both* outward roundings of a boundary.
At zero only orders two through six are used. -/
def scaledEndpointAll6 (steps : ℕ) (a : RI) : Six :=
  let k := searchSteps a.lo steps
  if a.hi = 0 then fun j => RI.rat 1 j.val
  else if 100 * scale ≤ 2^k * a.lo ∧ (k = 0 ∨ 2^k * a.hi ≤ 200 * scale) then
    scaledPositiveAll6 k a
  else fun _ => ⟨0, a.invPos.hi⟩

theorem scaledEndpointAll6_mem (steps : ℕ) {a : RI} {x : ℝ} (ha : a.Mem x)
    (hp : 0 < a.lo ∨ a = RI.point 0) (j : Fin 6) (hj : a = RI.point 0 → 0 < j.val) :
    (scaledEndpointAll6 steps a j).Mem (scaledExpInt (j.val+1) x) := by
  rcases hp with hp | rfl
  · have hx := RI.pos_of_lo_pos ha hp
    have hh : 0 < a.hi := hp.trans_le (by exact_mod_cast ha.1.trans ha.2)
    unfold scaledEndpointAll6
    rw [ite_eq_right hh.ne']
    split
    · rename_i h
      apply scaledPositiveAll6_mem _ ha hx _ _ j
      · apply (mul_le_mul_iff_left₀ scale_pos).mp
        rw [mul_assoc, mul_comm x]
        exact (show 100 * (scale:ℝ) ≤ (2:ℝ)^(searchSteps a.lo steps) * a.lo by
          exact_mod_cast h.1).trans (mul_le_mul_of_nonneg_left ha.1 (by positivity))
      · rcases h.2 with h | h
        · exact .inl h
        right
        apply (mul_le_mul_iff_left₀ scale_pos).mp
        rw [mul_assoc, mul_comm x]
        exact (mul_le_mul_of_nonneg_left ha.2 (by positivity)).trans
          (show (2:ℝ)^(searchSteps a.lo steps) * a.hi ≤ 200 * (scale:ℝ) by exact_mod_cast h)
    · refine ⟨?_, ?_⟩
      · simpa using mul_nonneg scale_pos.le (scaledExpInt_nonneg (j.val+1) x)
      · have hu := scaledExpInt_le (j.val+1) hx
        rw [one_div] at hu
        exact (mul_le_mul_of_nonneg_left hu scale_pos.le).trans (RI.mem_invPos ha hp).2
  · have hx : x = 0 := by
      have h := ha.1.antisymm ha.2
      simpa [RI.point, scale_pos.ne'] using h.symm
    rw [hx]
    have hn : 2 ≤ j.val+1 := Nat.succ_le_succ (hj rfl)
    exact mem_scaledExpIntBox_zero hn 0

def singleEndpoint (n steps : ℕ) (z : ℤ) : RI :=
  let k := searchSteps z steps
  if z = 0 then scaledExpIntBox n 0 (RI.point 0)
  else if 100 * scale ≤ 2^k * z ∧ (k = 0 ∨ 2^k * z ≤ 200 * scale) then
    scaledExpIntBox n k (RI.singleton z)
  else ⟨0, (RI.singleton z).invPos.hi⟩

theorem singleEndpoint_mem {n : ℕ} (hn : 0 < n) (steps : ℕ) {z : ℤ}
    (hz : 0 ≤ z) (hz' : z = 0 → 2 ≤ n) :
    (singleEndpoint n steps z).Mem (scaledExpInt n (z / (scale:ℝ))) := by
  unfold singleEndpoint
  dsimp only
  split
  · rename_i h
    simpa [h] using mem_scaledExpIntBox_zero (hz' h) 0
  · rename_i h
    have hp : 0 < z := by omega
    have hx := RI.pos_of_lo_pos (RI.mem_singleton z) hp
    split
    · rename_i h'
      apply mem_scaledExpIntBox hn _ (RI.mem_singleton z) hx
      · rw [← mul_div_assoc, le_div_iff₀ scale_pos]
        exact_mod_cast h'.1
      · rcases h'.2 with h₀ | h₀
        · exact Or.inl h₀
        right
        rw [← mul_div_assoc, div_le_iff₀ scale_pos]
        exact_mod_cast h₀
    · refine ⟨?_, ?_⟩
      · simpa using mul_nonneg scale_pos.le (scaledExpInt_nonneg n (z / (scale:ℝ)))
      · have hu := scaledExpInt_le n hx
        rw [one_div] at hu
        exact (mul_le_mul_of_nonneg_left hu scale_pos.le).trans
          (RI.mem_invPos (RI.mem_singleton z) hp).2

def scaledEndpoint (n steps : ℕ) (z : ℤ) : RI :=
  if h : 0 < n ∧ n ≤ 6 then
    scaledEndpointAll6 steps (RI.singleton z) ⟨n-1, by omega⟩
  else singleEndpoint n steps z

theorem endpoint_mem {n : ℕ} (hn : 0 < n) (steps : ℕ) {z : ℤ}
    (hz : 0 ≤ z) (hz' : z = 0 → 2 ≤ n) :
    (scaledEndpoint n steps z).Mem (scaledExpInt n (z / (scale:ℝ))) := by
  unfold scaledEndpoint
  split
  · rename_i h
    have hp : 0 < (RI.singleton z).lo ∨ RI.singleton z = RI.point 0 := by
      rcases hz.eq_or_lt with he | he
      · subst z; right; rfl
      · exact .inl he
    have hm := scaledEndpointAll6_mem steps (RI.mem_singleton z) hp
      ⟨n-1, by omega⟩ (fun he => by
        have he' := congrArg RI.lo he
        simp [RI.singleton, RI.point] at he'
        dsimp only
        exact Nat.sub_pos_of_lt (hz' he'))
    simpa only [Nat.sub_add_cancel hn] using hm
  · exact singleEndpoint_mem hn steps hz hz'

def scaledRange (n steps : ℕ) (x : RI) : RI :=
  ⟨(scaledEndpoint n steps x.hi).lo, (scaledEndpoint n steps x.lo).hi⟩

theorem scaledRange_mem {n : ℕ} (hn : 0 < n) (steps : ℕ) {x : RI} {t : ℝ}
    (ht : x.Mem t) (hx : 0 ≤ x.lo) (hx' : x.lo = 0 → 2 ≤ n) :
    (scaledRange n steps x).Mem (scaledExpInt n t) := by
  have hle : x.lo ≤ x.hi := by exact_mod_cast ht.1.trans ht.2
  have hl := endpoint_mem hn steps hx hx'
  have hr := endpoint_mem hn steps (hx.trans hle) (fun h => hx' (by omega))
  rcases hx.eq_or_lt with h | h
  · have hp : 0 ≤ (x.lo:ℝ)/scale := div_nonneg (by exact_mod_cast hx) scale_pos.le
    have hq := hp.trans (RI.lower_le ht)
    have ha := scaledExpInt_antitone_zero (hx' h.symm)
    exact ⟨hr.1.trans (mul_le_mul_of_nonneg_left
      (ha hq (hq.trans (RI.le_upper ht)) (RI.le_upper ht)) scale_pos.le),
      (mul_le_mul_of_nonneg_left (ha hp hq (RI.lower_le ht)) scale_pos.le).trans hl.2⟩
  · exact scaledExpInt_endpoint_bound ht h hl hr

def vsBox (x : RI) : ℕ → RI
  | 0 => x.invPos
  | n+1 => ((RI.point 1).add ((RI.point (n+1)).mul (vsBox x n))).mul x.invPos

theorem vsBox_mem {x : RI} {t : ℝ} (ht : x.Mem t) (hx : 0 < x.lo) (n : ℕ) :
    (vsBox x n).Mem (vs n t) := by
  induction n with
  | zero => exact RI.mem_invPos ht hx
  | succ n ih =>
    rw [vs, div_eq_mul_inv]
    have hk : (RI.point (n+1)).Mem ((n+1:ℕ):ℝ) := by
      simpa using RI.mem_point ((n:ℤ)+1)
    exact RI.mem_mul (RI.mem_add one_mem (RI.mem_mul hk ih)) (RI.mem_invPos ht hx)

def mixBox (p q : RI) := (CposBox.mul p).sub (CnegBox.mul q)

theorem mix_mem {p q : RI} {x y : ℝ} (hp : p.Mem x) (hq : q.Mem y) :
    (mixBox p q).Mem (CposVal*x - CnegVal*y) :=
  RI.mem_sub (RI.mem_mul CposBox_mem hp) (RI.mem_mul CnegBox_mem hq)

def vMixBox (s : RI) (i : ℕ) :=
  let x := cScaleBox.mul s
  mixBox (vsBox x (5+i)) (vsBox x (2+i))

def wMixBox (steps : ℕ) (s : RI) (i : ℕ) :=
  let x := cScaleBox.mul s
  mixBox (scaledRange (6-i) steps x) (scaledRange (3-i) steps x)

def shortBox (s : RI) (u : ℕ → RI) (i : ℕ) :=
  (expBox ((phBox.sub cScaleBox).mul s)).mul (u i)

def shortDBox (s : RI) (u : ℕ → RI) (i : ℕ) :=
  (phBox.mul (shortBox s u i)).sub (cScaleBox.mul (shortBox s u (i+1)))

abbrev JetBox := RI × RI × RI

def shortJetBox (s : RI) (u : ℕ → RI) : JetBox :=
  let e := expBox ((phBox.sub cScaleBox).mul s)
  let s0 := e.mul (u 0)
  let s1 := e.mul (u 1)
  let s2 := e.mul (u 2)
  let d0 := (phBox.mul s0).sub (cScaleBox.mul s1)
  let d1 := (phBox.mul s1).sub (cScaleBox.mul s2)
  (s0, d0, (phBox.mul d0).sub (cScaleBox.mul d1))

def evalVShortJetBox (s : RI) : JetBox := shortJetBox s (vMixBox s)
def evalWShortJetBox (steps : ℕ) (s : RI) : JetBox := shortJetBox s (wMixBox steps s)
def evalWShortDerivBox (steps : ℕ) (s : RI) : RI := shortDBox s (wMixBox steps s) 0

def ShortJetMem (v : JetBox) (m : Moments) (s : ℝ) : Prop :=
  v.1.Mem (short m 0 s) ∧ v.2.1.Mem (shortD m 0 s) ∧ v.2.2.Mem (shortDD m s)

theorem shortBox_mem {r : RI} {s : ℝ} {m : Moments} {u : ℕ → RI}
    (hs : r.Mem s) (hb : |s| ≤ 16) {i : ℕ} (hu : (u i).Mem (m i (cScale*s))) :
    (shortBox r u i).Mem (short m i s) := by
  apply RI.mem_mul _ hu
  apply mem_expBox (RI.mem_mul (RI.mem_sub ph_mem cScaleBox_mem) hs)
  rw [abs_mul]
  have h : |ph - cScale| ≤ (8:ℕ) :=
    abs_limit (RI.mem_sub ph_mem cScaleBox_mem) (by decide +kernel)
  exact (mul_le_mul h hb (abs_nonneg _) (by positivity)).trans (by norm_num)

theorem shortJet_mem {r : RI} {s : ℝ} {m : Moments} {u : ℕ → RI}
    (hs : r.Mem s) (hb : |s| ≤ 16) (hu : ∀ i ≤ 2, (u i).Mem (m i (cScale*s))) :
    ShortJetMem (shortJetBox r u) m s := by
  have h (i : ℕ) (hi : i ≤ 2) := shortBox_mem (m := m) (u := u) hs hb (hu i hi)
  have hd (i : ℕ) (hi : i ≤ 1) : (shortDBox r u i).Mem (shortD m i s) :=
    RI.mem_sub (RI.mem_mul ph_mem (h i (by omega)))
      (RI.mem_mul cScaleBox_mem (h (i+1) (by omega)))
  exact ⟨h 0 (by decide), hd 0 (by decide),
    RI.mem_sub (RI.mem_mul ph_mem (hd 0 (by decide)))
      (RI.mem_mul cScaleBox_mem (hd 1 (by decide)))⟩

end LJBoxCerts
