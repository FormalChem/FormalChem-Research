module

public import FormalChemResearch.UniversalIonization.Spectral.RealHydrogenRadial
public import FormalChemResearch.UniversalIonization.Spectral.RealHydrogenAngular
public import FormalChemResearch.UniversalIonization.Radii.FieldAnalysis.ConfigurationMeasurableEquiv

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-! The projected Coulomb inequality in physical space, grouped by principal
quantum number. The dilation of each bound state preserves its L² norm. -/

namespace AtomicIonization.Unconditional
open MeasureTheory OAI.CoulombAtom HydrogenAngular
open scoped ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {n m : ℕ} {a b : Label} {lam : ℝ} {f : Space → ℂ}

/-- The angular label contains the degree and one of its 2l+1 harmonics. -/
def hydrogenOrbital (n : ℕ) (a : Label) : Space → ℂ :=
  orbital a (fun r => (hydrogenRadial n a.1 r : ℂ))

theorem hydrogenOrbital_mem (ha : a.1 < n) : MemLp (hydrogenOrbital n a) 2 volume := by
  apply orbital_mem a (Complex.continuous_ofReal.comp (hydrogenRadial_continuous ha)).measurable
  simpa only [Function.comp_apply, Complex.norm_real] using (hydrogenRadial_memLp ha).norm.integrable_sq

theorem hydrogenOrbital_pair (ha : a.1 < n) (hb : b.1 < m) :
    (∫ x, conj (hydrogenOrbital n a x) * hydrogenOrbital m b x) =
      if n = m ∧ a = b then 1 else 0 := by
  rw [hydrogenOrbital, hydrogenOrbital, orbital_pair a b (hydrogenOrbital_mem ha) (hydrogenOrbital_mem hb)]
  by_cases h : a = b
  · subst b
    simp only [ite_true, and_true, Complex.conj_ofReal, ← Complex.ofReal_mul,
      integral_complex_ofReal, dr, hydrogenRadial_orthonormal ha hb]
    split <;> simp
  simp [h]

private theorem sum_by_shell (M : ℕ) (g : ℕ → Label → ℝ) :
    (∑ a ∈ below M, ∑ n ∈ Finset.Ioc a.1 M, g n a) =
      ∑ n ∈ Finset.Icc 1 M, ∑ a ∈ below n, g n a := by
  have h (a : Label) : Finset.Ioc a.1 M =
      (Finset.Icc 1 M).filter fun n => a.1 < n := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  simp_rw [h, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.sum_filter]
  have he : ((below M).filter fun a => a.1 < n) = below n := by
    ext a
    simp only [Finset.mem_filter, mem_below]
    exact and_iff_right_of_imp fun hlt => hlt.trans_le (Finset.mem_Icc.mp hn).2
  rw [he]

/-- Unit-charge gap with every lower shell projected out explicitly. -/
theorem hydrogen_projected_gap (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    hydrogenEnergy (M+1) * (∫ x, ‖f x‖^2) ≤ form f +
      ∑ n ∈ Finset.Icc 1 M, ∑ a ∈ below n, (hydrogenEnergy (M+1) - hydrogenEnergy n) *
        ‖∫ x, conj (hydrogenOrbital n a x) * f x‖^2 := by
  rw [← sum_by_shell M (fun n a => (hydrogenEnergy (M+1) - hydrogenEnergy n) *
    ‖∫ x, conj (hydrogenOrbital n a x) * f x‖^2)]
  have e : hydrogenEnergy (M+1) = -(1 / (2 * ((M : ℝ)+1)^2)) := by
    rw [hydrogenEnergy, Nat.cast_succ]
  rw [e]
  apply projected M hf hc
  intro a _
  rw [← e]
  refine (hydrogenRadial_projected_complex M a.1 (profile a hf hc)).trans_eq ?_
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun n hn => ?_)
  have ha := (Finset.mem_Ioc.mp hn).1
  rw [hydrogenOrbital, orbital_overlap a (hydrogenOrbital_mem ha) hf hc]
  simp only [Complex.conj_ofReal, dr]

/-- The square root of the Jacobian normalizes the scaled orbital. -/
def scaledHydrogenOrbital (lam : ℝ) (n : ℕ) (a : Label) (x : Space) :=
  Real.sqrt (lam^3) • hydrogenOrbital n a (lam • x)

theorem scaledHydrogenOrbital_mem (hlam : 0 < lam) (ha : a.1 < n) :
    MemLp (scaledHydrogenOrbital lam n a) 2 volume := by
  have h := hydrogenOrbital_mem ha
  have hs := Measure.quasiMeasurePreserving_smul (volume : Measure Space) hlam.ne'
  have hm : MemLp (fun x => hydrogenOrbital n a (lam • x)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (h.aestronglyMeasurable.comp_quasiMeasurePreserving hs)).mpr
      (h.norm.integrable_sq.comp_smul hlam.ne')
  exact hm.const_smul (Real.sqrt (lam^3))

private theorem dim_space : Module.finrank ℝ Space = 3 := by simp [Space]

theorem scaledHydrogenOrbital_pair (hlam : 0 < lam) (ha : a.1 < n) (hb : b.1 < m) :
    (∫ x, conj (scaledHydrogenOrbital lam n a x) * scaledHydrogenOrbital lam m b x) =
      if n = m ∧ a = b then 1 else 0 := by
  have h (z w : ℂ) :
      conj (Real.sqrt (lam^3) • z) * (Real.sqrt (lam^3) • w) =
        lam^3 • (conj z * w) := by
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
  simp only [scaledHydrogenOrbital, h, integral_smul]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun x => conj (hydrogenOrbital n a x) * hydrogenOrbital m b x) lam (hR := hlam.le),
    dim_space, smul_inv_smul₀ (by positivity), hydrogenOrbital_pair ha hb]

theorem scaledHydrogenOrbital_mass (hlam : 0 < lam) (ha : a.1 < n) :
    (∫ x, ‖scaledHydrogenOrbital lam n a x‖^2) = 1 := by
  have h := scaledHydrogenOrbital_pair hlam ha ha
  simp only [and_self, ite_true, Complex.conj_mul', ← Complex.ofReal_pow,
    integral_complex_ofReal] at h
  exact_mod_cast h

/-- All physical labels, without a cutoff in the principal quantum number. -/
abbrev HydrogenIndex := {p : ℕ × Label // p.2.1 < p.1}

def hydrogenL2 (hlam : 0 < lam) (p : HydrogenIndex) : Lp ℂ 2 (volume : Measure Space) :=
  (scaledHydrogenOrbital_mem hlam p.property).toLp _

theorem hydrogenL2_orthonormal (hlam : 0 < lam) :
    Orthonormal ℂ (hydrogenL2 hlam) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [hydrogenL2, hydrogenL2, OAI.Coulomb.inner_toLp_complex]
  refine (scaledHydrogenOrbital_pair hlam p.property q.property).trans ?_
  simp only [Subtype.ext_iff, Prod.ext_iff]

/-- One-electron energy in the directional-derivative convention of the slices. -/
def hydrogenQuadratic (lam : ℝ) (f : Space → ℂ) : ℝ :=
  (1/2 : ℝ) * (∑ i, ∫ x, ‖lineDeriv ℝ f x (spaceDirections i)‖^2) -
    lam * ∫ x, ‖f x‖^2 / ‖x‖

private theorem stretch_gradient (hlam : 0 < lam) (hf : ContDiff ℝ ∞ f) (v : Space) :
    (∫ x, ‖lineDeriv ℝ (stretch f lam⁻¹) x v‖^2) =
      lam * ∫ x, ‖lineDeriv ℝ f x v‖^2 := by
  let L := lam⁻¹ • ContinuousLinearMap.id ℝ Space
  have hd (x : Space) : lineDeriv ℝ (stretch f lam⁻¹) x v =
      lam⁻¹ • lineDeriv ℝ f (lam⁻¹ • x) v := by
    rw [((stretch_smooth hf _).differentiable (by simp) x).lineDeriv_eq_fderiv,
      (hf.differentiable (by simp) _).lineDeriv_eq_fderiv]
    change fderiv ℝ (f ∘ L) x v = _
    rw [fderiv_comp _ (hf.differentiable (by simp) _) L.differentiableAt, L.fderiv]
    exact map_smul (fderiv ℝ f (lam⁻¹ • x)) lam⁻¹ v
  have he := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => ‖lineDeriv ℝ f x v‖^2) hlam.le
  simp only [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul,
    he, dim_space, smul_eq_mul]
  field_simp

private theorem stretch_potential (hlam : 0 < lam) (f : Space → ℂ) :
    (∫ x, ‖stretch f lam⁻¹ x‖^2 / ‖x‖) = lam^2 * ∫ x, ‖f x‖^2 / ‖x‖ := by
  have he := Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖f x‖^2 / ‖x‖) hlam.le
  simp only [dim_space, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam),
    div_eq_mul_inv, mul_inv, inv_inv, mul_left_comm _ lam, integral_const_mul] at he
  unfold stretch
  simp only [div_eq_mul_inv]
  apply mul_left_cancel₀ hlam.ne'
  rw [← mul_assoc, ← pow_succ', he]

private theorem stretch_overlap (hlam : 0 < lam) (f : Space → ℂ) (n : ℕ) (a : Label) :
    ‖∫ x, conj (hydrogenOrbital n a x) * stretch f lam⁻¹ x‖^2 =
      lam^3 * ‖∫ x, conj (scaledHydrogenOrbital lam n a x) * f x‖^2 := by
  have he := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => conj (hydrogenOrbital n a (lam • x)) * f x) hlam.le
  simp only [dim_space, smul_inv_smul₀ hlam.ne'] at he
  have hs (z w : ℂ) : conj (Real.sqrt (lam^3) • z) * w =
      Real.sqrt (lam^3) • (conj z * w) := by
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc]
  simp only [stretch, he, scaledHydrogenOrbital, hs, integral_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ lam^3)]
  ring

/-- Scaled projected gap for all cutoffs, including the empty projection. -/
theorem hydrogen_projected_gap_scaled (hlam : 0 < lam) (M : ℕ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    lam^2 * hydrogenEnergy (M+1) * (∫ x, ‖f x‖^2) ≤ hydrogenQuadratic lam f +
      ∑ n ∈ Finset.Icc 1 M, ∑ a ∈ below n, lam^2 * (hydrogenEnergy (M+1) - hydrogenEnergy n) *
        ‖∫ x, conj (scaledHydrogenOrbital lam n a x) * f x‖^2 := by
  have hs := stretch_smooth hf lam⁻¹
  have hK : HasCompactSupport (stretch f lam⁻¹) := hc.comp_smul (inv_ne_zero hlam.ne')
  have hm : (∫ x, ‖stretch f lam⁻¹ x‖^2) = lam^3 * ∫ x, ‖f x‖^2 := by
    simpa only [dim_space, smul_eq_mul, stretch] using
      Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖f x‖^2) hlam.le
  have h := hydrogen_projected_gap M hs hK
  rw [hm, form_eq hs hK, stretch_potential hlam] at h
  simp_rw [stretch_gradient hlam hf, ← Finset.mul_sum, stretch_overlap hlam] at h
  apply (mul_le_mul_iff_right₀ hlam).mp
  refine le_trans (le_of_eq (by ring)) (h.trans_eq ?_)
  rw [mul_add, hydrogenQuadratic]
  congr 1
  · ring
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => by ring

end
end AtomicIonization.Unconditional
