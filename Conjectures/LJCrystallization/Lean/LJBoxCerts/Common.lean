import Conjectures.LJCrystallization.Lean.LJBochnerKernel
import Conjectures.LJCrystallization.Lean.LJMod36AtomicCert
import Conjectures.LJCrystallization.Lean.LJ2DAnalyticBridgeAndUniqueness
import Conjectures.LJCrystallization.Lean.LJA2ThetaPoisson
import Conjectures.LJCrystallization.Lean.LJMod36Spectral
import Conjectures.LJCrystallization.Lean.LJPeriodicUniquenessBridge
import Conjectures.LJCrystallization.Lean.LJKernelIV
import Conjectures.LJCrystallization.Lean.LJEwaldSpectral
import Conjectures.LJCrystallization.Lean.LJMod36Operators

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

private def freqEquiv : (Fin 16 ⊕ Fin 15) ≃ Fin 31 where
  toFun := Sum.elim positiveIndex (fun i => negativeIndex i.succ)
  invFun j := if h : 15 ≤ j.val then .inl ⟨j.val-15, by omega⟩
    else .inr ⟨14-j.val, by omega⟩
  left_inv := by decide
  right_inv := by decide

def foldCoeff (v : Fin 31 → ℂ) (j : Fin 16) :=
  if j = 0 then v (positiveIndex j) else v (positiveIndex j) + conj (v (negativeIndex j))

def alpha (a : FiniteSpace) := foldCoeff (finiteCoeff a)
def barrierCoeff (c : ℝ) (j : Fin 16) := (c : ℂ) * foldCoeff fourierCoeff j

private theorem fold_real (v : Fin 31 → ℂ) (f : ℝ → ℂ)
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

private theorem carrier_neg (k : ℝ) (out : Bool) (s t : ℝ) :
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

private theorem fold_carrier (v : Fin 31 → ℂ) (k : ℝ) (out : Bool) (s : ℝ) :
    (∑ j, v j * carrier k out s (freq j)).re = modeJet (foldCoeff v) k out 0 s := by
  simpa [modeJet] using fold_real v _ (carrier_neg k out s)

private theorem weighted_finite (a b : FiniteSpace) (s : ℝ) :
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

private theorem weighted_barrier (c : ℝ) (out : Bool) (s : ℝ) :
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

private theorem modeJet_hasDerivAt (v : Fin 16 → ℂ) (k : ℝ) (out : Bool) (n : ℕ) (s : ℝ) :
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

private def Step (m : Moments) (i : ℕ) : Prop :=
  ∀ x : ℝ, 0 < x → HasDerivAt (fun t => Real.exp (-t) * m i t)
    (-(Real.exp (-x) * m (i+1) x)) x

private theorem vStep (i : ℕ) : Step vMix i := by
  intro x hx
  convert ((vs_hasDerivAt (5+i) hx).const_mul CposVal).sub
    ((vs_hasDerivAt (2+i) hx).const_mul CnegVal) using 1
  · ext; simp only [vMix, Pi.sub_apply]; ring
  · simp only [vMix, ← Nat.add_assoc]; ring

private theorem wStep (i : ℕ) (hi : i ≤ 1) : Step wMix i := by
  intro x hx
  convert ((hasDerivAt_unscaled (n := 6-i) (by omega) hx).const_mul CposVal).sub
    ((hasDerivAt_unscaled (n := 3-i) (by omega) hx).const_mul CnegVal) using 1
  · ext; simp only [wMix, Pi.sub_apply]; ring
  · simp only [wMix, Nat.sub_sub]; ring

private theorem rawShort_hasDerivAt {m : Moments} {i : ℕ} (h : Step m i)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (rawShort m i) (-cScale * rawShort m (i+1) s) s := by
  convert (h _ (mul_pos cScale_pos hs)).comp s ((hasDerivAt_id' s).const_mul cScale) using 1
  · rfl
  · unfold rawShort; ring

private theorem short_hasDerivAt {m : Moments} {i : ℕ} (h : Step m i)
    {s : ℝ} (hs : 0 < s) : HasDerivAt (short m i) (shortD m i s) s := by
  rw [show short m i = fun t => shellWeight t * rawShort m i t from
      funext fun t => (weighted_short _ _ t).symm]
  have hw : HasDerivAt shellWeight (shellWeight s * (ph * 1)) s :=
    ((hasDerivAt_id' s).const_mul ph).exp
  convert hw.mul (rawShort_hasDerivAt h hs) using 1
  rw [shortD, ← weighted_short, ← weighted_short]
  ring

private theorem shortD_hasDerivAt {m : Moments} (h : Step m 0) (h' : Step m 1)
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

private theorem continuous_scaled {n : ℕ} (hn : 2 ≤ n) :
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

private theorem foldCoeffBox_mem {v : Fin 31 → CI} {u : Fin 31 → ℂ}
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

private theorem abs_limit {a : RI} {x : ℝ} {n : ℕ} (hx : a.Mem x)
    (h : a.abs.hi ≤ n * scale) : |x| ≤ n := by
  apply (RI.abs_bound hx).trans
  rw [div_le_iff₀ scale_pos]
  exact_mod_cast h

private theorem zero_mem : (RI.point 0).Mem 0 := by simpa using RI.mem_point 0
private theorem one_mem : (RI.point 1).Mem 1 := by simpa using RI.mem_point 1

def hBox := RI.rat 17 50
def bigHBox := RI.rat 27 50
def phBox := piBox.mul hBox

private theorem h_mem : hBox.Mem hDamp := by simpa [hBox, hDamp] using RI.mem_rat 17 50 (by decide)
private theorem bigH_mem : bigHBox.Mem HDamp := by simpa [bigHBox, HDamp] using RI.mem_rat 27 50 (by decide)
private theorem ph_mem : phBox.Mem ph := RI.mem_mul mem_piBox h_mem

private def searchSteps (z : ℤ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if 100 * scale ≤ z then 0 else searchSteps (2*z) k + 1

abbrev Six := Fin 6 → RI

private def quadCount (a : RI) : ℕ :=
  if a.hi ≤ 16*scale then 1 else if a.hi ≤ 32*scale then 2
  else if a.hi ≤ 64*scale then 4 else 8

private theorem quadCount_bound {a : RI} {x : ℝ} (ha : a.Mem x) (hx : x ≤ 128) :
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

private def quadNext (a e : RI) (n : ℕ) (q : RI) : RI :=
  (((RI.point 1).sub (e.divNat (2^n))).sub (a.mul q)).divNat n

private def quadAll6 (a e : RI) : Six :=
  let q0 := baseQuad (quadCount a) a
  let q1 := quadNext a e 1 q0
  let q2 := quadNext a e 2 q1
  let q3 := quadNext a e 3 q2
  let q4 := quadNext a e 4 q3
  let q5 := quadNext a e 5 q4
  ![q0, q1, q2, q3, q4, q5]

private theorem quadAll6_eq (a : RI) (j : Fin 6) :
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

private def singleEndpoint (n steps : ℕ) (z : ℤ) : RI :=
  let k := searchSteps z steps
  if z = 0 then scaledExpIntBox n 0 (RI.point 0)
  else if 100 * scale ≤ 2^k * z ∧ (k = 0 ∨ 2^k * z ≤ 200 * scale) then
    scaledExpIntBox n k (RI.singleton z)
  else ⟨0, (RI.singleton z).invPos.hi⟩

private theorem singleEndpoint_mem {n : ℕ} (hn : 0 < n) (steps : ℕ) {z : ℤ}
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

private theorem endpoint_mem {n : ℕ} (hn : 0 < n) (steps : ℕ) {z : ℤ}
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

private theorem mix_mem {p q : RI} {x y : ℝ} (hp : p.Mem x) (hq : q.Mem y) :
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

private theorem shortBox_mem {r : RI} {s : ℝ} {m : Moments} {u : ℕ → RI}
    (hs : r.Mem s) (hb : |s| ≤ 16) {i : ℕ} (hu : (u i).Mem (m i (cScale*s))) :
    (shortBox r u i).Mem (short m i s) := by
  apply RI.mem_mul _ hu
  apply mem_expBox (RI.mem_mul (RI.mem_sub ph_mem cScaleBox_mem) hs)
  rw [abs_mul]
  have h : |ph - cScale| ≤ (8:ℕ) :=
    abs_limit (RI.mem_sub ph_mem cScaleBox_mem) (by decide +kernel)
  exact (mul_le_mul h hb (abs_nonneg _) (by positivity)).trans (by norm_num)

private theorem shortJet_mem {r : RI} {s : ℝ} {m : Moments} {u : ℕ → RI}
    (hs : r.Mem s) (hb : |s| ≤ 16) (hu : ∀ i ≤ 2, (u i).Mem (m i (cScale*s))) :
    ShortJetMem (shortJetBox r u) m s := by
  have h (i : ℕ) (hi : i ≤ 2) := shortBox_mem (m := m) (u := u) hs hb (hu i hi)
  have hd (i : ℕ) (hi : i ≤ 1) : (shortDBox r u i).Mem (shortD m i s) :=
    RI.mem_sub (RI.mem_mul ph_mem (h i (by omega)))
      (RI.mem_mul cScaleBox_mem (h (i+1) (by omega)))
  exact ⟨h 0 (by decide), hd 0 (by decide),
    RI.mem_sub (RI.mem_mul ph_mem (hd 0 (by decide)))
      (RI.mem_mul cScaleBox_mem (hd 1 (by decide)))⟩

theorem evalVShortJetBox_mem {r : RI} {s : ℝ} (hs : r.Mem s)
    (hb : |s| ≤ 16) (hx : 0 < (cScaleBox.mul r).lo) :
    ShortJetMem (evalVShortJetBox r) vMix s := by
  apply shortJet_mem hs hb
  intro i _
  have h := vsBox_mem (RI.mem_mul cScaleBox_mem hs) hx
  exact mix_mem (h (5+i)) (h (2+i))

theorem evalWShortJetBox_mem (steps : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hb : |s| ≤ 16) (hx : 0 < (cScaleBox.mul r).lo) :
    ShortJetMem (evalWShortJetBox steps r) wMix s := by
  apply shortJet_mem hs hb
  intro i hi
  have h (n : ℕ) (hn : 0 < n) := scaledRange_mem hn steps
    (RI.mem_mul cScaleBox_mem hs) hx.le (fun _ => by omega)
  exact mix_mem (h (6-i) (by omega)) (h (3-i) (by omega))

theorem evalWShortDerivBox_mem (steps : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hb : |s| ≤ 16) (hx : 0 ≤ (cScaleBox.mul r).lo) :
    (evalWShortDerivBox steps r).Mem (shortD wMix 0 s) := by
  have h (n : ℕ) (hn : 2 ≤ n) := scaledRange_mem (n := n) (by omega) steps
    (RI.mem_mul cScaleBox_mem hs) hx (fun _ => hn)
  have hm (i : ℕ) (hi : i ≤ 1) :
      (shortBox r (wMixBox steps r) i).Mem (short wMix i s) := by
    apply shortBox_mem hs hb
    exact mix_mem (h (6-i) (by omega)) (h (3-i) (by omega))
  exact RI.mem_sub (RI.mem_mul ph_mem (hm 0 (by decide)))
    (RI.mem_mul cScaleBox_mem (hm 1 (by decide)))


/-! Damped waves on the real axis. Reducing the angle uses only integer
arithmetic. A failed reduction gives the unit square as a safe enclosure. -/

noncomputable def dampK (high : Bool) : ℝ := if high then HDamp else hDamp
def dampBox (high : Bool) := if high then bigHBox else hBox
def tBox (j : Fin 16) := RI.rat j.val 18
def denBox (high : Bool) (j : Fin 16) := ((dampBox high).pow 2).add ((tBox j).pow 2)
def xBox (high : Bool) (j : Fin 16) := (RI.rat 4 3).mul (denBox high j).invPos

def rateBox (high out : Bool) (j : Fin 16) : CI :=
  let k := dampBox high
  let t := tBox j
  let ip := CI.imag.mul (.ofReal piBox)
  if out then
    let x := xBox high j
    ip.mul (((CI.ofReal t).neg.mul (.ofReal x)).add
      (CI.imag.mul (.ofReal ((k.mul x).sub hBox))))
  else (CI.ofReal (piBox.mul (hBox.sub k))).add (ip.mul (.ofReal t))

def factorBox (high out : Bool) (j : Fin 16) : CI :=
  if out then
    ((CI.ofReal (dampBox high)).add (CI.imag.mul (.ofReal (tBox j)))).mul
      (.ofReal (bGeomBox.mul (denBox high j)).invPos)
  else CI.point 1

private theorem k_mem (high : Bool) : (dampBox high).Mem (dampK high) := by
  cases high
  · exact h_mem
  · exact bigH_mem

private theorem t_mem (j : Fin 16) : (tBox j).Mem (tFreq j) := by
  simpa [tBox, tFreq] using RI.mem_rat (j.val:ℤ) 18 (by decide)

private theorem den_mem (high : Bool) (j : Fin 16) :
    (denBox high j).Mem (waveDen (dampK high) (tFreq j)) :=
  RI.mem_add (RI.mem_pow (k_mem high) 2) (RI.mem_pow (t_mem j) 2)

private theorem den_pos : ∀ high j, 0 < (denBox high j).lo ∧
    0 < (bGeomBox.mul (denBox high j)).lo := by decide +kernel

theorem rateBox_mem (high out : Bool) (j : Fin 16) :
    (rateBox high out j).Mem (rate (dampK high) out (tFreq j)) := by
  have hx : (xBox high j).Mem (Xwave (dampK high) (tFreq j)) := by
    rw [Xwave, div_eq_mul_inv (4/3:ℝ)]
    exact RI.mem_mul (by simpa using RI.mem_rat 4 3 (by decide))
      (RI.mem_invPos (den_mem _ _) (den_pos high j).1)
  have hip := CI.mem_mul CI.mem_imag (CI.mem_ofReal mem_piBox)
  cases out
  · exact CI.mem_add (CI.mem_ofReal (RI.mem_mul mem_piBox (RI.mem_sub h_mem (k_mem high))))
      (CI.mem_mul hip (CI.mem_ofReal (t_mem j)))
  · exact CI.mem_mul hip (CI.mem_add
      (CI.mem_mul (CI.mem_neg (CI.mem_ofReal (t_mem j))) (CI.mem_ofReal hx))
      (CI.mem_mul CI.mem_imag (CI.mem_ofReal (RI.mem_sub (RI.mem_mul (k_mem high) hx) h_mem))))

theorem factorBox_mem (high out : Bool) (j : Fin 16) :
    (factorBox high out j).Mem (factor (dampK high) out (tFreq j)) := by
  cases out
  · simpa [factorBox, factor] using CI.mem_point 1
  · simp only [factor, ite_true, lambda, div_eq_mul_inv, ← Complex.ofReal_inv]
    exact CI.mem_mul (CI.mem_add (CI.mem_ofReal (k_mem high))
      (CI.mem_mul CI.mem_imag (CI.mem_ofReal (t_mem j))))
      (CI.mem_ofReal (RI.mem_invPos (RI.mem_mul bGeomBox_mem (den_mem high j))
        (den_pos high j).2))

def cisReduced (x : RI) : CI :=
  let q := (x.lo + x.hi + 2*piBox.lo) / (4*piBox.lo)
  if (reduced x q).abs.hi ≤ 4 * scale then cisBox x q
  else ⟨⟨-scale, scale⟩, ⟨-scale, scale⟩⟩

private theorem cisReduced_mem {x : RI} {t : ℝ} (ht : x.Mem t) :
    (cisReduced x).Mem (Complex.exp (Complex.I * t)) := by
  unfold cisReduced
  dsimp only
  split
  · rename_i h
    apply mem_cisBox ht
    have hh (q : ℤ) : (reduced x q).Mem (t - 2*q*Real.pi) := by
      simpa [reduced] using RI.mem_sub ht (RI.mem_mul (RI.mem_point (2*q)) mem_piBox)
    exact_mod_cast abs_limit (n := 4) (hh _) h
  · have hu {z : ℝ} (hz : |z| ≤ 1) : (RI.mk (-scale) scale).Mem z := by
      have ha := mul_le_mul_of_nonneg_left (abs_le.mp hz).1 scale_pos.le
      have hb := mul_le_mul_of_nonneg_left (abs_le.mp hz).2 scale_pos.le
      simpa [RI.Mem] using And.intro ha hb
    rw [mul_comm Complex.I]
    exact ⟨hu (by rw [Complex.exp_ofReal_mul_I_re]; exact Real.abs_cos_le_one _),
      hu (by rw [Complex.exp_ofReal_mul_I_im]; exact Real.abs_sin_le_one _)⟩

private theorem rate_limit : ∀ high out j, (rateBox high out j).re.abs.hi ≤ 16 * scale := by
  decide +kernel

def carrierBox (high out : Bool) (r : RI) (j : Fin 16) : CI :=
  let z := rateBox high out j
  (factorBox high out j).mul
    ((CI.ofReal (expBox (z.re.mul r) 11)).mul (cisReduced (z.im.mul r)))

theorem carrierBox_mem (high out : Bool) (j : Fin 16) {r : RI} {s : ℝ}
    (hs : r.Mem s) (hb : |s| ≤ 16) :
    (carrierBox high out r j).Mem (carrier (dampK high) out s (tFreq j)) := by
  let z := rate (dampK high) out (tFreq j)
  have hz := rateBox_mem high out j
  have hr : |z.re| ≤ (16:ℕ) := abs_limit hz.1 (rate_limit high out j)
  have he : Complex.exp (z*s) =
      (Real.exp (z.re*s) : ℂ) * Complex.exp (Complex.I * ((z.im*s:ℝ):ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_mul,
      ← Complex.re_add_im z]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add]
    ring_nf
  unfold carrier
  rw [he]
  refine CI.mem_mul (factorBox_mem _ _ _) (CI.mem_mul
    (CI.mem_ofReal (mem_expBox (RI.mem_mul hz.1 hs) 11 ?_)) (cisReduced_mem (RI.mem_mul hz.2 hs)))
  rw [abs_mul]
  exact (mul_le_mul hr hb (abs_nonneg _) (by positivity)).trans (by norm_num)

/-- Cache the four carrier families separately from the coefficients and
derivative orders. The same tables serve both the primal and the dual. -/
abbrev WaveTable := Bool → Bool → Fin 16 → CI

private def table16 (f : Fin 16 → CI) : Fin 16 → CI :=
  ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15]

private theorem table16_eq (f : Fin 16 → CI) : table16 f = f := by
  funext j
  fin_cases j <;> rfl

def carriers (r : RI) : WaveTable :=
  let a := table16 (carrierBox true false r)
  let b := table16 (carrierBox true true r)
  let c := table16 (carrierBox false false r)
  let d := table16 (carrierBox false true r)
  fun high out => if high then (if out then b else a) else (if out then d else c)

private theorem carriers_eq (r : RI) (high out : Bool) :
    carriers r high out = carrierBox high out r := by
  cases high <;> cases out <;> exact table16_eq _

def ratePowers : ℕ → WaveTable
  | 0 => fun _ _ _ => CI.point 1
  | n+1 =>
    let prev := ratePowers n
    fun high out j => (prev high out j).mul (rateBox high out j)

private theorem ratePowers_eq (n : ℕ) (high out : Bool) (j : Fin 16) :
    ratePowers n high out j = (rateBox high out j).pow n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ratePowers, CI.pow, ih]

def modeFrom (v : Fin 16 → CI) (high out : Bool) (p w : WaveTable) : RI :=
  RI.sum fun j => (((v j).mul (p high out j)).mul (w high out j)).re

def modeBox (v : Fin 16 → CI) (high out : Bool) (n : ℕ) (r : RI) : RI :=
  modeFrom v high out (ratePowers n) (carriers r)

private theorem modeBox_mem {v : Fin 16 → CI} {w : Fin 16 → ℂ}
    (hv : ∀ j, (v j).Mem (w j)) (high out : Bool) (n : ℕ) {r : RI} {s : ℝ}
    (hs : r.Mem s) (hb : |s| ≤ 16) :
    (modeBox v high out n r).Mem (modeJet w (dampK high) out n s) := by
  simp only [modeBox, modeFrom, ratePowers_eq, carriers_eq]
  exact RI.mem_sum fun j => (CI.mem_mul
    (CI.mem_mul (hv j) (CI.mem_pow (rateBox_mem high out j) n))
    (carrierBox_mem high out j hs hb)).1

def atomicFrom (B : CollapsedCoeffsBox) (dual : Bool) (p w : WaveTable) :=
  let a := if dual then B.c2Box else B.c1Box
  let b := if dual then B.c1Box else B.c2Box
  let c := if dual then B.d2Box else B.d1Box
  let d := if dual then B.d1Box else B.d2Box
  ((modeFrom a true false p w).add (modeFrom b true true p w)).add
    ((modeFrom c false false p w).add (modeFrom d false true p w))

def atomicBox (B : CollapsedCoeffsBox) (dual : Bool) (n : ℕ) (r : RI) :=
  atomicFrom B dual (ratePowers n) (carriers r)

noncomputable def atomic (a b : FiniteSpace) (dual : Bool) :=
  if dual then atomicH a b else atomicR a b

theorem atomicBox_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) (dual : Bool) (n : ℕ) {r : RI} {s : ℝ}
    (hs : r.Mem s) (hb : |s| ≤ 16) :
    (atomicBox B dual n r).Mem (atomic a b dual n s) := by
  cases dual
  · exact RI.mem_add (RI.mem_add (modeBox_mem h.c1 true false n hs hb)
      (modeBox_mem h.c2 true true n hs hb))
      (RI.mem_add (modeBox_mem h.d1 false false n hs hb) (modeBox_mem h.d2 false true n hs hb))
  · exact RI.mem_add (RI.mem_add (modeBox_mem h.c2 true false n hs hb)
      (modeBox_mem h.c1 true true n hs hb))
      (RI.mem_add (modeBox_mem h.d2 false false n hs hb) (modeBox_mem h.d1 false true n hs hb))


/-! A Taylor enclosure of the summed waves. Only the remainder needs a
whole-box wave evaluation. The lower derivatives use the common midpoint. -/

def midpointInt (r : RI) := (r.lo + r.hi) / 2
def midpointBox (r : RI) := RI.singleton (midpointInt r)
noncomputable def mid (r : RI) : ℝ := (midpointInt r : ℝ) / scale

private theorem mid_mem (r : RI) : (midpointBox r).Mem (mid r) := RI.mem_singleton _

private theorem mid_in {r : RI} {s : ℝ} (hs : r.Mem s) : r.Mem (mid r) := by
  have hle : r.lo ≤ r.hi := by exact_mod_cast hs.1.trans hs.2
  apply RI.mem_of_subset (mid_mem r)
  · change r.lo ≤ (r.lo+r.hi)/2
    omega
  · change (r.lo+r.hi)/2 ≤ r.hi
    omega

private theorem mem_segment {r : RI} {a b t : ℝ} (ha : r.Mem a) (hb : r.Mem b)
    (ht : t ∈ uIcc a b) : r.Mem t := by
  have h := uIcc_subset_Icc
    (show a ∈ Icc ((r.lo:ℝ)/scale) ((r.hi:ℝ)/scale) from ⟨RI.lower_le ha, RI.le_upper ha⟩)
    (show b ∈ Icc _ _ from ⟨RI.lower_le hb, RI.le_upper hb⟩) ht
  constructor
  · simpa [mul_comm] using (div_le_iff₀ scale_pos).mp h.1
  · simpa [mul_comm] using (le_div_iff₀ scale_pos).mp h.2

private theorem atomic_deriv (a b : FiniteSpace) (dual : Bool) (n : ℕ) (s : ℝ) :
    HasDerivAt (atomic a b dual n) (atomic a b dual (n+1) s) s := by
  cases dual
  · exact atomicJet_hasDerivAt a b (-C_abs) C_abs n s
  · exact atomicJet_hasDerivAt b a C_abs (-C_abs) n s

private theorem atomic_iter (a b : FiniteSpace) (dual : Bool) (n k : ℕ) :
    iteratedDeriv k (atomic a b dual n) = atomic a b dual (n+k) := by
  induction k with
  | zero => rw [iteratedDeriv_zero, Nat.add_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, ← Nat.add_assoc]
    exact funext fun s => (atomic_deriv a b dual (n+k) s).deriv

private theorem atomic_smooth (a b : FiniteSpace) (dual : Bool) (n k : ℕ) :
    ContDiff ℝ k (atomic a b dual n) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun s => (atomic_deriv a b dual n s).continuousAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s => (atomic_deriv a b dual n s).differentiableAt, by simp, ?_⟩
    rw [show deriv (atomic a b dual n) = atomic a b dual (n+1) from
      funext fun s => (atomic_deriv a b dual n s).deriv]
    exact ih _

private def taylorFrom (B : CollapsedCoeffsBox) (dual : Bool) (n degree : ℕ)
    (delta : RI) (center whole : WaveTable) : RI :=
  let term := fun i w =>
    ((atomicFrom B dual (ratePowers (n+i)) w).mul (delta.pow i)).divNat i.factorial
  (RI.rangeSum (fun i => term i center) (degree+1)).add (term (degree+1) whole)

def taylorBox (B : CollapsedCoeffsBox) (dual : Bool) (n degree : ℕ) (r : RI) : RI :=
  let m := midpointBox r
  taylorFrom B dual n degree (r.sub m) (carriers m) (carriers r)

private theorem taylor_identity (a b : FiniteSpace) (dual : Bool) (n degree : ℕ)
    (s c : ℝ) : ∃ t ∈ uIcc c s, atomic a b dual n s =
      (∑ i ∈ Finset.range (degree+1), atomic a b dual (n+i) c * (s-c)^i / i.factorial) +
        atomic a b dual (n+(degree+1)) t * (s-c)^(degree+1) / (degree+1).factorial := by
  by_cases h : c = s
  · subst s
    refine ⟨c, left_mem_uIcc, ?_⟩
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
  have hc : ContDiffOn ℝ ((degree : WithTop ℕ∞)+1) (atomic a b dual n) (uIcc c s) := by
    simpa only [Nat.cast_succ] using (atomic_smooth a b dual n (degree+1)).contDiffOn
      (s := uIcc c s)
  obtain ⟨t, ht, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h hc
  rw [atomic_iter, taylor_within_apply] at he
  refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
  rw [sub_eq_iff_eq_add.mp he, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h)
    (atomic_smooth a b dual n i).contDiffAt left_mem_uIcc, atomic_iter, smul_eq_mul]
  ring

theorem taylorBox_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace} (h : B.Valid a b)
    (dual : Bool) (n degree : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hb : r.abs.hi ≤ 16*scale) :
    (taylorBox B dual n degree r).Mem (atomic a b dual n s) := by
  obtain ⟨t,ht,he⟩ := taylor_identity a b dual n degree s (mid r)
  have hlim (y : ℝ) (hy : r.Mem y) : |y| ≤ 16 := by
    exact_mod_cast abs_limit (n := 16) hy hb
  have hm := mid_in hs
  have hδ := RI.mem_sub hs (mid_mem r)
  have ht' := mem_segment hm hs ht
  rw [he]
  exact RI.mem_add (RI.mem_rangeSum (fun i => RI.mem_divNat
      (RI.mem_mul (atomicBox_mem h dual (n+i) (mid_mem r) (hlim _ hm))
        (RI.mem_pow hδ i)) (Nat.factorial_pos i)) (degree+1))
    (RI.mem_divNat (RI.mem_mul (atomicBox_mem h dual (n+(degree+1)) ht' (hlim _ ht'))
      (RI.mem_pow hδ (degree+1))) (Nat.factorial_pos _))

def evalAtomicJetBox (B : CollapsedCoeffsBox) (r : RI) (degree : ℕ := 6) : JetBox × JetBox :=
  let m := midpointBox r
  let center := carriers m
  let whole := carriers r
  let t := fun dual n => taylorFrom B dual n degree (r.sub m) center whole
  let jet := fun dual => (t dual 0, t dual 1, t dual 2)
  (jet false, jet true)

def AtomicJetMem (jet : JetBox) (f : ℕ → ℝ → ℝ) (s : ℝ) :=
  jet.1.Mem (f 0 s) ∧ jet.2.1.Mem (f 1 s) ∧ jet.2.2.Mem (f 2 s)

theorem evalAtomicJetBox_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace} (h : B.Valid a b)
    {r : RI} {s : ℝ} (hs : r.Mem s) (hb : r.abs.hi ≤ 16*scale) (degree : ℕ := 6) :
    AtomicJetMem (evalAtomicJetBox B r degree).1 (atomicR a b) s ∧
    AtomicJetMem (evalAtomicJetBox B r degree).2 (atomicH a b) s :=
  ⟨⟨taylorBox_mem h false 0 degree hs hb, taylorBox_mem h false 1 degree hs hb,
      taylorBox_mem h false 2 degree hs hb⟩,
    ⟨taylorBox_mem h true 0 degree hs hb, taylorBox_mem h true 1 degree hs hb,
      taylorBox_mem h true 2 degree hs hb⟩⟩


/-! Rational partitions are converted outwards. In particular, adjacent
non-dyadic endpoints never leave a gap. -/

def ratBox (q : ℚ) := RI.rat q.num q.den
def intervalBox (l u : ℚ) : RI := ⟨(ratBox l).lo, (ratBox u).hi⟩

theorem ratBox_mem (q : ℚ) : (ratBox q).Mem (q : ℝ) := by
  rw [Rat.cast_def]
  exact RI.mem_rat _ _ q.den_pos

theorem intervalBox_mem {l u : ℚ} {s : ℝ} (h : s ∈ Icc (l:ℝ) (u:ℝ)) :
    (intervalBox l u).Mem s :=
  ⟨(ratBox_mem l).1.trans (mul_le_mul_of_nonneg_left h.1 scale_pos.le),
    (mul_le_mul_of_nonneg_left h.2 scale_pos.le).trans (ratBox_mem u).2⟩

private theorem le_of_lo {x y : ℝ} {r t : RI} (hx : r.Mem x) (hy : t.Mem y)
    (h : r.hi ≤ t.lo) : x ≤ y :=
  (RI.le_upper hx).trans ((div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le).trans
    (RI.lower_le hy))

def checkOriginDualSlopeBox (B : CollapsedCoeffsBox) (steps : ℕ) (r : RI)
    (degree : ℕ := 3) : Bool :=
  decide (0 ≤ (cScaleBox.mul r).lo ∧ r.abs.hi ≤ 16*scale ∧
    44*scale ≤ ((evalWShortDerivBox steps r).add (taylorBox B true 1 degree r)).lo)

theorem checkOriginDualSlopeBox_sound {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {steps degree : ℕ} {r : RI}
    (hc : checkOriginDualSlopeBox B steps r degree = true)
    {s : ℝ} (hs : r.Mem s) (hpos : 0 < s) :
    44 ≤ deriv (JH_ref a b) s := by
  obtain ⟨hx,hb,hd⟩ := of_decide_eq_true hc
  have hl : |s| ≤ 16 := by exact_mod_cast abs_limit (n := 16) hs hb
  rw [JH_ref_deriv a b hpos]
  exact le_of_lo (by simpa using RI.mem_point 44 : (RI.point 44).Mem 44)
    (RI.mem_add (evalWShortDerivBox_mem steps hs hl hx) (taylorBox_mem h true 1 degree hs hb))
    (by simpa [RI.point, mul_comm] using hd)

theorem origin_dual_slope {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {steps degree : ℕ} {l u : ℚ}
    (hc : checkOriginDualSlopeBox B steps (intervalBox l u) degree = true) :
    ∀ s ∈ Icc (l:ℝ) (u:ℝ) ∩ Ioo 0 (1/25),
      HasDerivAt (JH_ref a b) (deriv (JH_ref a b) s) s ∧ 44 ≤ deriv (JH_ref a b) s :=
  fun _ hs => ⟨(JH_ref_hasDerivAt a b hs.2.1).differentiableAt.hasDerivAt,
    checkOriginDualSlopeBox_sound h hc (intervalBox_mem hs.1) hs.2.1⟩

private theorem vs_pos (n : ℕ) {x : ℝ} (h : 0 < x) : 0 < vs n x := by
  induction n with
  | zero => exact inv_pos.mpr h
  | succ n ih => rw [vs]; positivity

private theorem vs_growth (n : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    ((n+1:ℕ):ℝ) * vs n x ≤ vs (n+1) x := by
  rw [vs, le_div_iff₀ hx]
  exact (mul_le_of_le_one_right (mul_nonneg (by positivity) (vs_pos n hx).le) hx').trans
    (le_add_of_nonneg_left zero_le_one)

private theorem vMix_pos (i : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    0 < vMix i x := by
  have hp := RI.pos_of_lo_pos CposBox_mem (by decide +kernel)
  have hm : CnegVal < 3 * CposVal := RI.lt_of_hi_lt_lo CnegBox_mem
    (RI.mem_mul (by simpa using RI.mem_point 3 : (RI.point 3).Mem 3) CposBox_mem)
    (by decide +kernel)
  have step (n : ℕ) (hn : 2 ≤ n) : 3 * vs n x ≤ vs (n+1) x :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ n+1 by omega))
      (vs_pos n hx).le).trans (vs_growth n hx hx')
  have mono (n : ℕ) (hn : 2 ≤ n) : vs n x ≤ vs (n+1) x :=
    (by linarith [vs_pos n hx] : vs n x ≤ 3 * vs n x).trans (step n hn)
  have h : 3 * vs (2+i) x ≤ vs (5+i) x := by
    rw [show 5+i = (2+i)+1+1+1 by omega]
    exact (step _ (by omega)).trans ((mono _ (by omega)).trans (mono _ (by omega)))
  apply sub_pos.mpr
  calc
    _ < 3 * CposVal * vs (2+i) x := mul_lt_mul_of_pos_right hm (vs_pos _ hx)
    _ = CposVal * (3 * vs (2+i) x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le

private theorem origin_scaled {s : ℝ} (hs : s ∈ Ioc 0 (1/25)) :
    0 < cScale*s ∧ cScale*s ≤ 1/2 := by
  have h : cScale < 4 := RI.lt_of_hi_lt_lo cScaleBox_mem
    (by simpa using RI.mem_point 4 : (RI.point 4).Mem 4) (by decide +kernel)
  exact ⟨mul_pos cScale_pos hs.1, by nlinarith [hs.1, hs.2]⟩

theorem V_short_ref_strictAntiOn : StrictAntiOn V_short_ref (Ioc 0 (1/25)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact continuousOn_of_forall_continuousAt fun _ hs =>
      (rawShort_hasDerivAt (vStep 0) hs.1).continuousAt
  intro s hs
  have ht := interior_subset hs
  obtain ⟨hx,hx'⟩ := origin_scaled ht
  rw [V_short_ref, (rawShort_hasDerivAt (vStep 0) ht.1).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos cScale_pos)
    (mul_pos (Real.exp_pos _) (vMix_pos 1 hx (by linarith)))

def originEnd := RI.rat 1 25
def originBox : RI := ⟨0, originEnd.hi⟩
def originLower := (vMixBox originEnd 0).divNat 2

private theorem originLower_mem :
    originLower.Mem (vMix 0 (cScale*(1/25)) / 2) := by
  have he : originEnd.Mem (1/25) := by simpa [originEnd] using RI.mem_rat 1 25 (by decide)
  have h := vsBox_mem (RI.mem_mul cScaleBox_mem he) (by decide +kernel)
  simpa only [Nat.cast_ofNat, originLower, vMixBox, vMix, Nat.add_zero] using
    RI.mem_divNat (mix_mem (h 5) (h 2)) (by decide : 0 < 2)

private theorem originV_lower {s : ℝ} (hs : s ∈ Ioc 0 (1/25)) :
    vMix 0 (cScale*(1/25)) / 2 ≤ shellWeight s * V_short_ref s := by
  have he : (1/25:ℝ) ∈ Ioc 0 (1/25) := ⟨by norm_num, le_rfl⟩
  obtain ⟨hx,hx'⟩ := origin_scaled he
  have hm := vMix_pos 0 hx (by linarith)
  have hV : vMix 0 (cScale*(1/25)) / 2 ≤ V_short_ref (1/25) := by
    rw [V_short_ref, rawShort, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ hm.le
    linarith [Real.add_one_le_exp (-(cScale*(1/25)))]
  have hw : 1 ≤ shellWeight s :=
    Real.one_le_exp_iff.mpr (mul_nonneg (mul_pos Real.pi_pos hDamp_pos).le hs.1.le)
  have h := hV.trans (V_short_ref_strictAntiOn.antitoneOn hs he hs.2)
  exact h.trans (le_mul_of_one_le_left ((half_pos hm).le.trans h) hw)

def checkOriginPrimalPosBox (B : CollapsedCoeffsBox) : Bool :=
  decide (scale ≤ (originLower.sub (atomicBox B false 0 originBox)).lo)

theorem origin_primal_all_pos {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) (hc : checkOriginPrimalPosBox B = true) :
    ∀ s ∈ Ioc 0 (1/25), tail_curv_err 0 < JR_ref a b s := by
  intro s hs
  have he : originEnd.Mem (1/25) := by simpa [originEnd] using RI.mem_rat 1 25 (by decide)
  have ho : originBox.Mem s :=
    ⟨by simpa [originBox] using (mul_pos scale_pos hs.1).le,
      (mul_le_mul_of_nonneg_left hs.2 scale_pos.le).trans he.2⟩
  have hb : |s| ≤ 16 := by rw [abs_of_pos hs.1]; linarith [hs.2]
  have hl : 1 ≤ vMix 0 (cScale*(1/25)) / 2 - atomicR a b 0 s :=
    le_of_lo one_mem (RI.mem_sub originLower_mem (atomicBox_mem h false 0 ho hb))
      (by simpa [RI.point] using of_decide_eq_true hc)
  rw [JR_ref, mul_sub, F1_ref_compressed]
  exact (lj_mod36_curvature_envelopes_certified.1.trans (by norm_num : (145:ℝ)/1000 < 1)).trans_le
    (hl.trans (sub_le_sub (originV_lower hs) le_rfl))


/-! Conversion to the operator's reference solution. The positive-radius
identity is local so it transfers the derivative at every finite node. -/

abbrev OperatorData := LJMod36Operators.OperatorCertHypotheses CposVal CnegVal

private theorem cScale_eq : LJMod36Operators.cScale = cScale := by
  unfold LJMod36Operators.cScale bGeom cScale tStar
  ring

private theorem vs_eq (n : ℕ) (x : ℝ) : LJMod36Operators.vs n x = vs n x := by
  induction n with
  | zero => simp [vs, LJMod36Operators.vs]
  | succ n ih => rw [LJMod36Operators.vs, vs, ih]

theorem V_short_ref_eq {s : ℝ} (hs : 0 < s) :
    LJMod36Operators.V_short_profile CposVal CnegVal s = V_short_ref s := by
  rw [LJMod36Operators.V_short_moments _ _ hs, LJMod36Operators.physical, cScale_eq]
  have hx := mul_pos cScale_pos hs
  change CposVal * LJMod36Operators.moment (↑(5:ℕ)) _ -
    CnegVal * LJMod36Operators.moment (↑(2:ℕ)) _ = _
  rw [LJMod36Operators.moment_nat 5 hx, LJMod36Operators.moment_nat 2 hx, vs_eq, vs_eq]
  simp only [V_short_ref, rawShort, vMix, Nat.add_zero]
  ring

theorem W_short_ref_eq {s : ℝ} (hs : 0 ≤ s) :
    LJMod36Operators.W_short_profile CposVal CnegVal s = W_short_ref s := by
  rw [LJMod36Operators.W_short_moments _ _ hs, LJMod36Operators.physical, cScale_eq]
  change CposVal * LJMod36Operators.moment (-↑(6:ℕ)) _ -
    CnegVal * LJMod36Operators.moment (-↑(3:ℕ)) _ = _
  rw [LJMod36Operators.moment_neg 6, LJMod36Operators.moment_neg 3]
  simp only [W_short_ref, rawShort, wMix, Nat.sub_zero, LJMod36Operators.scaledExpInt,
    scaledExpInt]
  ring

theorem F_ref_eq (a b : FiniteSpace) (c d s : ℝ) :
    LJMod36Operators.rawPairProfile (a,0) (b,0) c d s = F_ref a b c d s := by
  open ContinuousLinearMap in
    simp only [LJMod36Operators.rawPairProfile, LJMod36Operators.atomProfile, F_ref,
      rawPairProfile, rawSpec, map_zero, zero_add, smul_apply, smul_eq_mul, Complex.add_re,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  ring

theorem JR_fin_eq (H : OperatorData) {s : ℝ} (hs : 0 < s) :
    LJMod36Operators.JR_fin H s = JR_ref H.a1_fin H.a2_fin s := by
  rw [LJMod36Operators.JR_fin, LJMod36Operators.JR_exact_profile _ _ _ hs, V_short_ref_eq hs]
  change shellWeight s * (V_short_ref s - LJMod36Operators.rawPairProfile
    (H.a1_fin,0) (H.a2_fin,0) (-C_abs) C_abs s) = _
  rw [F_ref_eq]
  rfl

theorem JH_fin_eq (H : OperatorData) {s : ℝ} (hs : 0 ≤ s) :
    LJMod36Operators.JH_fin H s = JH_ref H.a1_fin H.a2_fin s := by
  rw [LJMod36Operators.JH_fin, LJMod36Operators.JH_exact_profile _ _ _ hs, W_short_ref_eq hs]
  change shellWeight s * (W_short_ref s + LJMod36Operators.rawPairProfile
    (H.a2_fin,0) (H.a1_fin,0) C_abs (-C_abs) s) = _
  rw [F_ref_eq]
  rfl

theorem JR_fin_deriv_eq (H : OperatorData) {s : ℝ} (hs : 0 < s) :
    deriv (LJMod36Operators.JR_fin H) s = deriv (JR_ref H.a1_fin H.a2_fin) s :=
  Filter.EventuallyEq.deriv_eq ((lt_mem_nhds hs).mono fun _ ht => JR_fin_eq H ht)

theorem JH_fin_deriv_eq (H : OperatorData) {s : ℝ} (hs : 0 < s) :
    deriv (LJMod36Operators.JH_fin H) s = deriv (JH_ref H.a1_fin H.a2_fin) s :=
  Filter.EventuallyEq.deriv_eq ((lt_mem_nhds hs).mono fun _ ht => JH_fin_eq H (le_of_lt ht))

theorem origin_primal_fin (H : OperatorData) {B : CollapsedCoeffsBox}
    (h : B.Valid H.a1_fin H.a2_fin) (hc : checkOriginPrimalPosBox B = true) :
    ∀ s ∈ Ioc 0 (1/25), tail_curv_err 0 * (1-s)^2 < LJMod36Operators.JR_fin H s := by
  intro s hs
  rw [JR_fin_eq H hs.1]
  have he : 0 ≤ tail_curv_err 0 := by
    norm_num [tail_curv_err, finiteColumn, LJMod36AtomicCert.tailColumn, a_tail_bound,
      delta_af_bound, finiteError, plusTail, minusTail, rhoPlus, rhoMinus, delta, bB, beta,
      betaResidual, Nplus, Nminus, sumNormA, YT_sum, C_abs, KTV]
  exact lt_of_le_of_lt (mul_le_of_le_one_right he (by nlinarith [hs.1, hs.2]))
    (origin_primal_all_pos h hc s hs)

theorem origin_dual_fin (H : OperatorData) {B : CollapsedCoeffsBox}
    (h : B.Valid H.a1_fin H.a2_fin) {steps degree : ℕ} {r : RI}
    (hc : checkOriginDualSlopeBox B steps r degree = true) {s : ℝ} (hs : r.Mem s)
    (hp : 0 < s) : HasDerivAt (LJMod36Operators.JH_fin H)
      (deriv (LJMod36Operators.JH_fin H) s) s ∧ 44 ≤ deriv (LJMod36Operators.JH_fin H) s := by
  rw [JH_fin_deriv_eq H hp]
  exact ⟨((JH_ref_hasDerivAt _ _ hp).differentiableAt.hasDerivAt).congr_of_eventuallyEq
    ((lt_mem_nhds hp).mono fun _ ht => JH_fin_eq H (le_of_lt ht)),
    checkOriginDualSlopeBox_sound h hc hs hp⟩


/-! Two-sided mean value formulas. In the near case the auxiliary
function has two equal endpoint values and a zero derivative at the node. -/

private theorem secant {f g : ℝ → ℝ} {x y : ℝ} (hne : x ≠ y)
    (hd : ∀ t ∈ uIcc x y, HasDerivAt f (g t) t) :
    ∃ t ∈ uIoo x y, f y - f x = g t * (y-x) := by
  rcases hne.lt_or_gt with h | h
  · rw [uIcc_of_le h.le] at hd
    rw [uIoo_of_le h.le]
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd z (Ioo_subset_Icc_self hz))
    exact ⟨t, ht, ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩
  · rw [uIcc_of_ge h.le] at hd
    rw [uIoo_comm, uIoo_of_le h.le]
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd z (Ioo_subset_Icc_self hz))
    refine ⟨t, ht, ?_⟩
    linear_combination (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he

private theorem rolle {f g : ℝ → ℝ} {x y : ℝ} (hne : x ≠ y)
    (hd : ∀ t ∈ uIcc x y, HasDerivAt f (g t) t) (he : f y = f x) :
    ∃ t ∈ uIcc x y, x ≠ t ∧ g t = 0 := by
  obtain ⟨t,ht,hh⟩ := secant hne hd
  refine ⟨t, Ioo_subset_Icc_self ht, ?_, ?_⟩
  · rintro rfl
    rcases hne.lt_or_gt with h | h
    · rw [uIoo_of_le h.le] at ht
      exact lt_irrefl _ ht.1
    · rw [uIoo_comm, uIoo_of_le h.le] at ht
      exact lt_irrefl _ ht.2
  · rw [he, sub_self] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (sub_ne_zero.mpr hne.symm)

theorem double_zero_taylor {f : ℝ → ℝ} {m s : ℝ} (hne : s ≠ m)
    (h0 : f m = 0) (h1 : deriv f m = 0)
    (hd : ∀ t ∈ uIcc m s, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t) :
    ∃ t ∈ uIcc m s, f s = deriv (deriv f) t * (s-m)^2 / 2 := by
  let g := fun x => (s-m)^2 * f x - f s * (x-m)^2
  let g' := fun x => (s-m)^2 * deriv f x - f s * (2*(x-m))
  let g'' := fun x => (s-m)^2 * deriv (deriv f) x - f s * 2
  have hg (t) (ht : t ∈ uIcc m s) : HasDerivAt g (g' t) t := by
    convert (((hd t ht).1.hasDerivAt.const_mul ((s-m)^2)).sub
      ((((hasDerivAt_id' t).sub_const m).pow 2).const_mul (f s))) using 1
    simp [g']
  have hg' (t) (ht : t ∈ uIcc m s) : HasDerivAt g' (g'' t) t := by
    convert (((hd t ht).2.hasDerivAt.const_mul ((s-m)^2)).sub
      ((((hasDerivAt_id' t).sub_const m).const_mul 2).const_mul (f s))) using 1
    simp [g'']
  obtain ⟨x,hx,hne',hz⟩ := rolle hne.symm hg (by simp [g, h0, mul_comm])
  obtain ⟨t,ht,_,he⟩ := rolle hne' (fun t ht => hg' t (uIcc_subset_uIcc_left hx ht))
    (by rw [hz]; simp [g', h1])
  refine ⟨t, uIcc_subset_uIcc_left hx ht, ?_⟩
  unfold g'' at he
  linarith only [he]

abbrev ZeroJet (f : ℝ → ℝ) (m : ℝ) := f m = 0 ∧ deriv f m = 0

def JetMem (v : JetBox) (f : ℝ → ℝ) (s : ℝ) :=
  v.1.Mem (f s) ∧ v.2.1.Mem (deriv f s) ∧ v.2.2.Mem (deriv (deriv f) s)

private def slackFrom (B : CollapsedCoeffsBox) (degree : ℕ) (r : RI) (w : JetBox) :
    JetBox × JetBox :=
  let z := evalAtomicJetBox B r degree
  let v := evalVShortJetBox r
  ((v.1.sub z.1.1, v.2.1.sub z.1.2.1, v.2.2.sub z.1.2.2),
    (w.1.add z.2.1, w.2.1.add z.2.2.1, w.2.2.add z.2.2.2))

private theorem slackFrom_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) (degree : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hp : 0 < (cScaleBox.mul r).lo) (hb : r.abs.hi ≤ 16*scale)
    {w : JetBox} (hw : ShortJetMem w wMix s) :
    JetMem (slackFrom B degree r w).1 (JR_ref a b) s ∧
    JetMem (slackFrom B degree r w).2 (JH_ref a b) s := by
  have ht : |s| ≤ 16 := by exact_mod_cast abs_limit (n := 16) hs hb
  have hs' := pos_of_mul_pos_right (RI.pos_of_lo_pos (RI.mem_mul cScaleBox_mem hs) hp)
    cScale_pos.le
  obtain ⟨v0,v1,v2⟩ := evalVShortJetBox_mem hs ht hp
  obtain ⟨w0,w1,w2⟩ := hw
  obtain ⟨⟨r0,r1,r2⟩,⟨d0,d1,d2⟩⟩ := evalAtomicJetBox_mem h hs hb degree
  unfold JetMem
  rw [JR_ref_deriv2 a b hs', JH_ref_deriv2 a b hs', JR_ref_deriv a b hs',
    JH_ref_deriv a b hs', JR_ref_eq, JH_ref_eq]
  exact ⟨⟨RI.mem_sub v0 r0, RI.mem_sub v1 r1, RI.mem_sub v2 r2⟩,
    ⟨RI.mem_add w0 d0, RI.mem_add w1 d1, RI.mem_add w2 d2⟩⟩


def evalSlackJetBox (B : CollapsedCoeffsBox) (steps degree : ℕ) (r : RI) : JetBox × JetBox :=
  slackFrom B degree r (evalWShortJetBox steps r)

theorem evalSlackJetBox_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) (steps degree : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hp : 0 < (cScaleBox.mul r).lo) (hb : r.abs.hi ≤ 16*scale) :
    JetMem (evalSlackJetBox B steps degree r).1 (JR_ref a b) s ∧
    JetMem (evalSlackJetBox B steps degree r).2 (JH_ref a b) s :=
  slackFrom_mem h degree hs hp hb (evalWShortJetBox_mem steps hs
    (by exact_mod_cast abs_limit (n := 16) hs hb) hp)

def nodeInside (m : ℕ) (r : RI) :=
  decide (r.lo ≤ scale * m ∧ scale * m ≤ r.hi)

private theorem node_mem {m : ℕ} {r : RI} (h : nodeInside m r = true) : r.Mem m := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true h
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

def farBox (r : RI) (v : JetBox) (center : RI) :=
  v.1.imax (center.add (v.2.1.mul (r.sub (midpointBox r))))

private theorem farBox_mem {r : RI} {v : JetBox} {center : RI} {s : ℝ} {f : ℝ → ℝ}
    (hs : r.Mem s) (hc : center.Mem (f (mid r)))
    (hv : ∀ t, r.Mem t → JetMem v f t) (hd : ∀ t, r.Mem t → DifferentiableAt ℝ f t) :
    (farBox r v center).Mem (f s) := by
  have hm := mid_in hs
  have hex : ∃ t, r.Mem t ∧ f s = f (mid r) + deriv f t * (s-mid r) := by
    by_cases he : mid r = s
    · exact ⟨s, hs, by simp [he]⟩
    obtain ⟨t,ht,hh⟩ := secant he (fun t ht => (hd t (mem_segment hm hs ht)).hasDerivAt)
    exact ⟨t, mem_segment hm hs (Ioo_subset_Icc_self ht), by linarith only [hh]⟩
  obtain ⟨t,ht,he⟩ := hex
  have h := RI.mem_add hc (RI.mem_mul (hv t ht).2.1 (RI.mem_sub hs (mid_mem r)))
  rw [← he] at h
  simpa only [farBox, max_self] using RI.mem_max (hv s hs).1 h

def checkSide (m : ℕ) (err : ℚ) (r : RI) (v : JetBox) (center : RI) : Bool :=
  if nodeInside m r then
    decide ((ratBox err).hi + (ratBox err).hi < v.2.2.lo)
  else
    decide (((ratBox err).mul ((r.sub (RI.point m)).pow 2)).hi < (farBox r v center).lo)

private theorem checkSide_sound {m : ℕ} {err : ℚ} {r : RI} {v : JetBox} {center : RI}
    {f : ℝ → ℝ} (hc : checkSide m err r v center = true)
    (h0 : ZeroJet f m) (hm : center.Mem (f (mid r)))
    (hv : ∀ t, r.Mem t → JetMem v f t)
    (hd : ∀ t, r.Mem t → DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ m) :
    (err:ℝ) * (s-m)^2 < f s := by
  unfold checkSide at hc
  split at hc
  · rename_i hi
    have seg := fun t (ht : t ∈ uIcc (m:ℝ) s) => mem_segment (node_mem hi) hs ht
    obtain ⟨t,ht,he⟩ := double_zero_taylor hne h0.1 h0.2 (fun x hx => hd x (seg x hx))
    have hlt := RI.lt_of_hi_lt_lo (RI.mem_add (ratBox_mem err) (ratBox_mem err))
      (hv _ (seg t ht)).2.2 (of_decide_eq_true hc)
    rw [he]
    linarith only [mul_lt_mul_of_pos_right hlt (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  · have hn : (RI.point m).Mem (m:ℝ) := by simpa using RI.mem_point (m:ℤ)
    exact RI.lt_of_hi_lt_lo (RI.mem_mul (ratBox_mem err) (RI.mem_pow (RI.mem_sub hs hn) 2))
      (farBox_mem hs hm hv (fun t ht => (hd t ht).1)) (of_decide_eq_true hc)

def admissible (r : RI) := decide (0 < (cScaleBox.mul r).lo ∧ r.abs.hi ≤ 16*scale)

def checkHalfCellOnce (B : CollapsedCoeffsBox) (steps m : ℕ) (errRat : ℚ) (r : RI)
    (degree : ℕ := 6) : Bool :=
  let v := evalSlackJetBox B steps degree r
  let c := evalSlackJetBox B steps 0 (midpointBox r)
  admissible r && admissible (midpointBox r) &&
    checkSide m errRat r v.1 c.1.1 && checkSide m errRat r v.2 c.2.1

theorem checkHalfCellOnce_sound {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {steps m degree : ℕ} {errRat : ℚ} {r : RI}
    (hc : checkHalfCellOnce B steps m errRat r degree = true)
    (hz : ZeroJet (JR_ref a b) m ∧ ZeroJet (JH_ref a b) m)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ m) :
    (errRat:ℝ) * (s-m)^2 < JR_ref a b s ∧ (errRat:ℝ) * (s-m)^2 < JH_ref a b s := by
  simp only [checkHalfCellOnce, Bool.and_eq_true, admissible, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hp,hb⟩,⟨hp',hb'⟩⟩,hr⟩,hh⟩ := hc
  have hpos (t : ℝ) (ht : r.Mem t) : 0 < t :=
    pos_of_mul_pos_right (RI.pos_of_lo_pos (RI.mem_mul cScaleBox_mem ht) hp) cScale_pos.le
  have v (t : ℝ) (ht : r.Mem t) := evalSlackJetBox_mem h steps degree ht hp hb
  have c := evalSlackJetBox_mem h steps 0 (mid_mem r) hp' hb'
  exact ⟨checkSide_sound hr hz.1 c.1.1 (fun t ht => (v t ht).1)
      (fun t ht => ⟨(JR_ref_hasDerivAt a b (hpos t ht)).differentiableAt,
        (JR_ref_deriv_hasDerivAt a b (hpos t ht)).differentiableAt⟩) hs hne,
    checkSide_sound hh hz.2 c.2.1 (fun t ht => (v t ht).2)
      (fun t ht => ⟨(JH_ref_hasDerivAt a b (hpos t ht)).differentiableAt,
        (JH_ref_deriv_hasDerivAt a b (hpos t ht)).differentiableAt⟩) hs hne⟩

/-- A far interval can straddle a turning point of the lower estimate.
In that case use the same direct and mean-value bounds on its two halves.
The dyadic midpoint belongs to both halves. -/
def checkHalfCellBox (B : CollapsedCoeffsBox) (steps m : ℕ) (errRat : ℚ) (r : RI)
    (degree : ℕ := 6) : Bool :=
  let check := fun x => checkHalfCellOnce B steps m errRat x degree
  admissible r && (check r || (!nodeInside m r &&
    check ⟨r.lo, midpointInt r⟩ && check ⟨midpointInt r, r.hi⟩))

theorem checkHalfCellBox_sound {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {steps m degree : ℕ} {errRat : ℚ} {r : RI}
    (hc : checkHalfCellBox B steps m errRat r degree = true)
    (hz : ZeroJet (JR_ref a b) m ∧ ZeroJet (JH_ref a b) m)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ m) :
    (errRat:ℝ) * (s-m)^2 < JR_ref a b s ∧ (errRat:ℝ) * (s-m)^2 < JH_ref a b s := by
  simp only [checkHalfCellBox, Bool.and_eq_true, Bool.or_eq_true] at hc
  rcases hc.2 with hc | ⟨⟨_,hl⟩,hu⟩
  · exact checkHalfCellOnce_sound h hc hz hs hne
  · rcases le_total ((scale:ℝ)*s) (midpointInt r : ℝ) with hs' | hs'
    · exact checkHalfCellOnce_sound h hl hz ⟨hs.1,hs'⟩ hne
    · exact checkHalfCellOnce_sound h hu hz ⟨hs',hs.2⟩ hne

theorem half_cell_strict {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {steps m degree : ℕ} {errRat : ℚ} {r : RI}
    (hc : checkHalfCellBox B steps m errRat r degree = true)
    (hz : ZeroJet (JR_ref a b) m ∧ ZeroJet (JH_ref a b) m)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ m) (he : tail_curv_err (min (m:ℝ) s) ≤ errRat) :
    tail_curv_err (min (m:ℝ) s) * (s-m)^2 < JR_ref a b s ∧
    tail_curv_err (min (m:ℝ) s) * (s-m)^2 < JH_ref a b s := by
  obtain ⟨hr,hd⟩ := checkHalfCellBox_sound h hc hz hs hne
  have hle := mul_le_mul_of_nonneg_right he (sq_nonneg (s-m))
  exact ⟨hle.trans_lt hr, hle.trans_lt hd⟩

theorem finite_zero_jet (H : OperatorData) (i : Fin 10) :
    ZeroJet (JR_ref H.a1_fin H.a2_fin) (finiteNodes i) ∧
    ZeroJet (JH_ref H.a1_fin H.a2_fin) (finiteNodes i) := by
  have hp : 0 < (finiteNodes i : ℝ) := by
    exact_mod_cast (show ∀ j, 0 < finiteNodes j by decide) i
  unfold ZeroJet
  rw [← JR_fin_eq H hp, ← JR_fin_deriv_eq H hp, ← JH_fin_eq H hp.le, ← JH_fin_deriv_eq H hp]
  simpa [LJMod36Operators.radius, LJMod36Operators.fNode] using
    LJMod36Operators.finiteRef_hermite H i

theorem half_cell_fin (H : OperatorData) {B : CollapsedCoeffsBox}
    (h : B.Valid H.a1_fin H.a2_fin) (i : Fin 10) {steps degree : ℕ} {errRat : ℚ} {r : RI}
    (hc : checkHalfCellBox B steps (finiteNodes i) errRat r degree = true)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ finiteNodes i)
    (he : tail_curv_err (min (finiteNodes i : ℝ) s) ≤ errRat) :
    tail_curv_err (min (finiteNodes i : ℝ) s) * (s-finiteNodes i)^2 <
      LJMod36Operators.JR_fin H s ∧
    tail_curv_err (min (finiteNodes i : ℝ) s) * (s-finiteNodes i)^2 <
      LJMod36Operators.JH_fin H s := by
  have hp : 0 < s := by
    have h' := hc
    simp only [checkHalfCellBox, Bool.and_eq_true, admissible, decide_eq_true_eq] at h'
    exact pos_of_mul_pos_right (RI.pos_of_lo_pos (RI.mem_mul cScaleBox_mem hs) h'.1.1)
      cScale_pos.le
  rw [JR_fin_eq H hp, JH_fin_eq H hp.le]
  exact half_cell_strict h hc (finite_zero_jet H i) hs hne he


/-- Adjacent closed intervals may overlap, and the end intervals may
extend beyond the target. The proof needs no ordering of the right ends. -/
theorem cover_Icc_of_list {α : Type*} [LinearOrder α] {P : α → Prop} {L R : α}
    (boxes : List (α × α)) (hne : boxes ≠ [])
    (hl : (boxes.head hne).1 ≤ L) (hr : R ≤ (boxes.getLast hne).2)
    (chain : boxes.IsChain (fun u v => v.1 ≤ u.2))
    (valid : ∀ p ∈ boxes, ∀ s ∈ Icc p.1 p.2, P s) :
    ∀ s ∈ Icc L R, P s := by
  intro s hs
  have hx := hl.trans hs.1
  have hy := hs.2.trans hr
  clear hl hr hs
  induction boxes with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact valid x (by simp) s ⟨hx, hy⟩
    | cons y ys =>
      rcases le_or_gt s x.2 with h | h
      · exact valid x (by simp) s ⟨hx, h⟩
      obtain ⟨hxy,ht⟩ := List.isChain_cons_cons.mp chain
      exact ih (by simp) ht (fun p hp => valid p (List.mem_cons_of_mem _ hp))
        (hxy.trans h.le) hy

/-! Adjacent rational endpoints. One evaluation covers both dyadic roundings
at each internal boundary. The integer comparisons check that each supplied
endpoint interval really encloses the required endpoint of cScale * r. -/

private def boundary (q : ℚ) := if q = 0 then RI.point 0 else cScaleBox.mul (ratBox q)

private def fits (l u r : RI) : Bool :=
  let x := cScaleBox.mul r
  decide ((0 < l.lo ∨ l = RI.point 0) ∧ 0 < u.lo ∧
    l.lo ≤ x.lo ∧ x.lo ≤ l.hi ∧ u.lo ≤ x.hi ∧ x.hi ≤ u.hi)

private def between (fl fu : Six) (n : ℕ) : RI :=
  let j : Fin 6 := ⟨(n-1)%6, Nat.mod_lt _ (by decide)⟩
  ⟨(fu j).lo, (fl j).hi⟩

private def Bounds (fl fu : Six) (r : RI) : Prop :=
  ∀ {s : ℝ}, r.Mem s → ∀ n : ℕ, 0 < n → n ≤ 6 → ((cScaleBox.mul r).lo = 0 → 2 ≤ n) →
    (between fl fu n).Mem (scaledExpInt n (cScale*s))

private theorem bounds_of_fits (steps : ℕ) {l u r : RI} (h : fits l u r = true) :
    Bounds (scaledEndpointAll6 steps l) (scaledEndpointAll6 steps u) r := by
  obtain ⟨hl,hu,hll,hlh,hul,huh⟩ := of_decide_eq_true h
  let x := cScaleBox.mul r
  have hz (h₀ : l = RI.point 0) : x.lo = 0 := by
    subst l
    change (RI.point 0).lo ≤ x.lo at hll
    change x.lo ≤ (RI.point 0).hi at hlh
    simpa [RI.point] using hlh.antisymm hll
  have hx : 0 ≤ x.lo := hl.elim (fun h => h.le.trans hll) (fun h => (hz h).ge)
  have h₁ : l.Mem ((x.lo:ℝ) / scale) := RI.mem_of_subset (RI.mem_singleton _) hll hlh
  have h₂ : u.Mem ((x.hi:ℝ) / scale) := RI.mem_of_subset (RI.mem_singleton _) hul huh
  intro s hs n hn hn' hn₀
  have ht := RI.mem_mul cScaleBox_mem hs
  let j : Fin 6 := ⟨(n-1)%6, Nat.mod_lt _ (by decide)⟩
  have hj : j.val+1 = n := by dsimp [j]; omega
  have hleft := scaledEndpointAll6_mem steps h₁ hl j (fun h => by
    have := hn₀ (hz h)
    omega)
  have hright := scaledEndpointAll6_mem steps h₂ (.inl hu) j (fun h => by
    simp [h, RI.point] at hu)
  rw [hj] at hleft hright
  rcases hx.eq_or_lt with h | h
  · have hp : 0 ≤ (x.lo:ℝ)/scale := div_nonneg (by exact_mod_cast hx) scale_pos.le
    have hq := hp.trans (RI.lower_le ht)
    have ha := scaledExpInt_antitone_zero (hn₀ h.symm)
    exact ⟨hright.1.trans (mul_le_mul_of_nonneg_left
      (ha hq (hq.trans (RI.le_upper ht)) (RI.le_upper ht)) scale_pos.le),
      (mul_le_mul_of_nonneg_left (ha hp hq (RI.lower_le ht)) scale_pos.le).trans hleft.2⟩
  · exact scaledExpInt_endpoint_bound ht h hleft hright

private def wFrom (fl fu : Six) (i : ℕ) : RI :=
  mixBox (between fl fu (6-i)) (between fl fu (3-i))

private theorem wFrom_mem {r : RI} {fl fu : Six} (h : Bounds fl fu r)
    {s : ℝ} (hs : r.Mem s) (hb : |s| ≤ 16) (hx : 0 < (cScaleBox.mul r).lo) :
    ShortJetMem (shortJetBox r (wFrom fl fu)) wMix s := by
  apply shortJet_mem hs hb
  intro i hi
  exact mix_mem (h hs (6-i) (by omega) (by omega) (by omega))
    (h hs (3-i) (by omega) (by omega) (by omega))

private theorem wFrom_deriv_mem {r : RI} {fl fu : Six} (h : Bounds fl fu r)
    {s : ℝ} (hs : r.Mem s) (hb : |s| ≤ 16) :
    (shortJetBox r (wFrom fl fu)).2.1.Mem (shortD wMix 0 s) := by
  have hm (i : ℕ) (hi : i ≤ 1) :
      (shortBox r (wFrom fl fu) i).Mem (short wMix i s) := by
    apply shortBox_mem hs hb
    exact mix_mem (h hs (6-i) (by omega) (by omega) (by omega))
      (h hs (3-i) (by omega) (by omega) (by omega))
  exact RI.mem_sub (RI.mem_mul ph_mem (hm 0 (by decide)))
    (RI.mem_mul cScaleBox_mem (hm 1 (by decide)))

private abbrev PairCheck := RI → RI → RI → Six → Six → Bool

private def checkPairs (check : PairCheck) (steps : ℕ) (l : ℚ) (fl : Six) : List ℚ → Bool
  | [] => false
  | u :: rest =>
    let r := intervalBox l u
    let fu := scaledEndpointAll6 steps (boundary u)
    fits (boundary l) (boundary u) r && check r (boundary l) (boundary u) fl fu &&
      (rest.isEmpty || checkPairs check steps u fu rest)

private def chain (check : PairCheck) (steps : ℕ) : List ℚ → Bool
  | [] => false
  | l :: rest => checkPairs check steps l (scaledEndpointAll6 steps (boundary l)) rest

private theorem chain_sound {check : PairCheck} {steps : ℕ} {qs : List ℚ} {P : ℝ → Prop}
    (h : chain check steps qs = true)
    (sound : ∀ {r l u}, Bounds (scaledEndpointAll6 steps l) (scaledEndpointAll6 steps u) r →
      check r l u (scaledEndpointAll6 steps l) (scaledEndpointAll6 steps u) = true →
      ∀ s, r.Mem s → P s) :
    ∀ s ∈ Icc ((qs.headD 0 : ℚ) : ℝ) ((qs.getLast?.getD 0 : ℚ) : ℝ), P s := by
  cases qs with
  | nil => contradiction
  | cons l rest =>
    rw [chain] at h
    induction rest generalizing l with
    | nil => contradiction
    | cons u rest ih =>
      rw [checkPairs] at h
      obtain ⟨hpair,ht⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hf,hc⟩ := Bool.and_eq_true_iff.mp hpair
      have here := sound (bounds_of_fits steps hf) hc
      intro s hs
      cases rest with
      | nil => exact here s (intervalBox_mem (l := l) (u := u) hs)
      | cons v vs =>
        rcases le_or_gt s (u:ℝ) with hu | hu
        · exact here s (intervalBox_mem ⟨hs.1, hu⟩)
        · exact ih u ht s ⟨hu.le, hs.2⟩

/-- On the forty small intervals the centre and the remainder enclosure
can be shared across the entire origin region. Only the Taylor displacement
and the short-range part depend on the small interval. -/
private def originSlopeTaylor (B : CollapsedCoeffsBox) (degree : ℕ) (r : RI) : RI :=
  let m := midpointBox originBox
  taylorFrom B true 1 degree (r.sub m) (carriers m) (carriers originBox)

private theorem originSlopeTaylor_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) (degree : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s) (ho : originBox.Mem s) :
    (originSlopeTaylor B degree r).Mem (atomicH a b 1 s) := by
  obtain ⟨t,ht,he⟩ := taylor_identity a b true 1 degree s (mid originBox)
  have hlim (y : ℝ) (hy : originBox.Mem y) : |y| ≤ 16 := by
    exact_mod_cast abs_limit (n := 16) hy (by decide +kernel)
  have hm := mid_in ho
  have hδ := RI.mem_sub hs (mid_mem originBox)
  have ht' := mem_segment hm ho ht
  change (originSlopeTaylor B degree r).Mem (atomic a b true 1 s)
  rw [he]
  exact RI.mem_add (RI.mem_rangeSum (fun i => RI.mem_divNat
      (RI.mem_mul (atomicBox_mem h true (1+i) (mid_mem originBox) (hlim _ hm))
        (RI.mem_pow hδ i)) (Nat.factorial_pos i)) (degree+1))
    (RI.mem_divNat (RI.mem_mul (atomicBox_mem h true (1+(degree+1)) ht' (hlim _ ht'))
      (RI.mem_pow hδ (degree+1))) (Nat.factorial_pos _))

private def originPair (B : CollapsedCoeffsBox) (degree : ℕ) : PairCheck :=
  fun r _ _ fl fu => decide (r.abs.hi ≤ 16*scale ∧ 44*scale ≤
    ((shortJetBox r (wFrom fl fu)).2.1.add (originSlopeTaylor B degree r)).lo)

def checkOriginDualChain (B : CollapsedCoeffsBox) (steps : ℕ) (qs : List ℚ)
    (degree : ℕ := 3) : Bool :=
  chain (originPair B degree) steps qs

theorem origin_dual_chain_fin (H : OperatorData) {B : CollapsedCoeffsBox}
    (h : B.Valid H.a1_fin H.a2_fin) {steps degree : ℕ} {qs : List ℚ}
    (hc : checkOriginDualChain B steps qs degree = true) :
    ∀ s ∈ Icc ((qs.headD 0 : ℚ) : ℝ) ((qs.getLast?.getD 0 : ℚ) : ℝ),
      s ∈ Ioc 0 (1/25) → 44 ≤ deriv (LJMod36Operators.JH_fin H) s := by
  refine chain_sound (check := originPair B degree) (steps := steps) (qs := qs) hc ?_
  intro r l u hf hp s hs ho
  obtain ⟨hb,hd⟩ := of_decide_eq_true hp
  have hl : |s| ≤ 16 := by exact_mod_cast abs_limit (n := 16) hs hb
  have he : originEnd.Mem (1/25) := by simpa [originEnd] using RI.mem_rat 1 25 (by decide)
  have hor : originBox.Mem s :=
    ⟨by simpa [originBox] using (mul_pos scale_pos ho.1).le,
      (mul_le_mul_of_nonneg_left ho.2 scale_pos.le).trans he.2⟩
  rw [JH_fin_deriv_eq H ho.1, JH_ref_deriv _ _ ho.1]
  exact le_of_lo (by simpa using RI.mem_point 44 : (RI.point 44).Mem 44)
    (RI.mem_add (wFrom_deriv_mem hf hs hl) (originSlopeTaylor_mem h degree hs hor))
    (by simpa [RI.point, mul_comm] using hd)

/-- At the midpoint only the value is needed. Use the very same carrier
argument as the Taylor polynomial, without a second midpoint operation. -/
private def centerFrom (B : CollapsedCoeffsBox) (p : RI) (fm : Six) : RI × RI :=
  let waves := carriers p
  let v := (evalVShortJetBox p).1
  let w := (shortJetBox p (wFrom fm fm)).1
  (v.sub (atomicFrom B false (ratePowers 0) waves),
   w.add (atomicFrom B true (ratePowers 0) waves))

private theorem centerFrom_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {p : RI} {fm : Six} (hf : Bounds fm fm p) {t : ℝ}
    (ht : p.Mem t) (hp : 0 < (cScaleBox.mul p).lo) (hb : p.abs.hi ≤ 16*scale) :
    (centerFrom B p fm).1.Mem (JR_ref a b t) ∧
    (centerFrom B p fm).2.Mem (JH_ref a b t) := by
  have ht' : |t| ≤ 16 := by exact_mod_cast abs_limit (n := 16) ht hb
  rw [JR_ref_eq, JH_ref_eq]
  exact ⟨RI.mem_sub (evalVShortJetBox_mem ht ht' hp).1 (atomicBox_mem h false 0 ht ht'),
    RI.mem_add (wFrom_mem hf ht ht' hp).1 (atomicBox_mem h true 0 ht ht')⟩

private def halfOnce (B : CollapsedCoeffsBox) (steps m : ℕ) (err : ℚ) (degree : ℕ)
    (r : RI) (fl fu : Six) : Bool :=
  let p := midpointBox r
  let x := cScaleBox.mul p
  let fm := scaledEndpointAll6 steps x
  let v := slackFrom B degree r (shortJetBox r (wFrom fl fu))
  let c := centerFrom B p fm
  admissible r && admissible p && fits x x p &&
    checkSide m err r v.1 c.1 && checkSide m err r v.2 c.2

private theorem halfOnce_sound {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {steps m degree : ℕ} {err : ℚ} {r : RI} {fl fu : Six}
    (hf : Bounds fl fu r)
    (hc : halfOnce B steps m err degree r fl fu = true)
    (hz : ZeroJet (JR_ref a b) m ∧ ZeroJet (JH_ref a b) m)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ m) :
    (err:ℝ) * (s-m)^2 < JR_ref a b s ∧ (err:ℝ) * (s-m)^2 < JH_ref a b s := by
  simp only [halfOnce, Bool.and_eq_true, admissible, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hp,hb⟩,⟨hp',hb'⟩⟩,hm⟩,hr⟩,hh⟩ := hc
  have hpos (t : ℝ) (ht : r.Mem t) : 0 < t :=
    pos_of_mul_pos_right (RI.pos_of_lo_pos (RI.mem_mul cScaleBox_mem ht) hp) cScale_pos.le
  have v (t : ℝ) (ht : r.Mem t) := slackFrom_mem h degree ht hp hb
    (wFrom_mem hf ht (by exact_mod_cast abs_limit (n := 16) ht hb) hp)
  have c := centerFrom_mem h (bounds_of_fits steps hm) (mid_mem r) hp' hb'
  exact ⟨checkSide_sound hr hz.1 c.1 (fun t ht => (v t ht).1)
      (fun t ht => ⟨(JR_ref_hasDerivAt a b (hpos t ht)).differentiableAt,
        (JR_ref_deriv_hasDerivAt a b (hpos t ht)).differentiableAt⟩) hs hne,
    checkSide_sound hh hz.2 c.2 (fun t ht => (v t ht).2)
      (fun t ht => ⟨(JH_ref_hasDerivAt a b (hpos t ht)).differentiableAt,
        (JH_ref_deriv_hasDerivAt a b (hpos t ht)).differentiableAt⟩) hs hne⟩

private def halfPair (B : CollapsedCoeffsBox) (steps m : ℕ) (err : ℚ)
    (degree : ℕ) : PairCheck :=
  fun r l u fl fu =>
    let check := halfOnce B steps m err degree
    let p := midpointInt r
    let x := cScaleBox.mul (midpointBox r)
    let fm := scaledEndpointAll6 steps x
    let rl : RI := ⟨r.lo, p⟩
    let ru : RI := ⟨p, r.hi⟩
    admissible r && (check r fl fu || (!nodeInside m r &&
      fits l x rl && fits x u ru && check rl fl fm && check ru fm fu))

def checkHalfCellChain (B : CollapsedCoeffsBox) (steps m : ℕ) (err : ℚ)
    (qs : List ℚ) (degree : ℕ := 6) : Bool :=
  chain (halfPair B steps m err degree) steps qs

theorem half_cell_chain_fin (H : OperatorData) {B : CollapsedCoeffsBox}
    (h : B.Valid H.a1_fin H.a2_fin) (i : Fin 10) {steps degree : ℕ}
    {err : ℚ} {qs : List ℚ}
    (hc : checkHalfCellChain B steps (finiteNodes i) err qs degree = true) :
    ∀ s ∈ Icc ((qs.headD 0 : ℚ) : ℝ) ((qs.getLast?.getD 0 : ℚ) : ℝ),
      s ≠ finiteNodes i → tail_curv_err (min (finiteNodes i : ℝ) s) ≤ err →
      tail_curv_err (min (finiteNodes i : ℝ) s) * (s-finiteNodes i)^2 <
        LJMod36Operators.JR_fin H s ∧
      tail_curv_err (min (finiteNodes i : ℝ) s) * (s-finiteNodes i)^2 <
        LJMod36Operators.JH_fin H s := by
  refine chain_sound (check := halfPair B steps (finiteNodes i) err degree)
    (steps := steps) (qs := qs) hc ?_
  intro r l u hf hcheck s hs hne he
  simp only [halfPair, Bool.and_eq_true, Bool.or_eq_true] at hcheck
  have hp := pos_of_mul_pos_right
    (RI.pos_of_lo_pos (RI.mem_mul cScaleBox_mem hs) (of_decide_eq_true hcheck.1).1) cScale_pos.le
  rw [JR_fin_eq H hp, JH_fin_eq H hp.le]
  have hz := finite_zero_jet H i
  have finish {r' : RI} {fl fu : Six} (hf' : Bounds fl fu r')
      (hc' : halfOnce B steps (finiteNodes i) err degree r' fl fu = true) (hs' : r'.Mem s) :=
    let hpair := halfOnce_sound h hf' hc' hz hs' hne
    let hle := mul_le_mul_of_nonneg_right he (sq_nonneg (s-finiteNodes i))
    And.intro (hle.trans_lt hpair.1) (hle.trans_lt hpair.2)
  rcases hcheck.2 with hfull | ⟨⟨⟨⟨_,hfl⟩,hfu⟩,hl⟩,hu⟩
  · exact finish hf hfull hs
  · rcases le_total ((scale:ℝ)*s) (midpointInt r : ℝ) with hs' | hs'
    · exact finish (bounds_of_fits steps hfl) hl ⟨hs.1,hs'⟩
    · exact finish (bounds_of_fits steps hfu) hu ⟨hs',hs.2⟩

end LJBoxCerts
