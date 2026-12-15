import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealRadialIntegrals
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.FormDomain.SumForm
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Atom

namespace W4Ionization.Unconditional

open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open SecondPeriod.SlaterTrials
noncomputable section
set_option maxHeartbeats 800000

private def singlet (s : Spins 2) : ℝ := ((s 1).val : ℝ) - (s 0).val

private theorem two_perms (p : Equiv.Perm (Fin 2)) : p = 1 ∨ p = Equiv.swap 0 1 := by
  have h := p.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  by_cases e : p 0 = 0
  · left
    ext i
    fin_cases i <;> simp <;> omega
  · right
    ext i
    fin_cases i <;> simp <;> omega

private theorem singlet_perm (p : Equiv.Perm (Fin 2)) (s : Spins 2) :
    singlet (s ∘ p) = (p.sign : ℤ) * singlet s := by
  rcases two_perms p with rfl | rfl
  · simp
  · simp [singlet, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]

private theorem singlet_norm : ∑ s : Spins 2, singlet s ^ 2 = 2 := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm (fun s => singlet s ^ 2)]
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, singlet, finTwoArrowEquiv]

private def productState (a b : ℝ) : FormVector 2 where
  value _ x := slaterOrbital 0 a (x 0) * slaterOrbital 0 b (x 1)
  gradient _ i d x := if i = 0 then slaterGradient 0 a d (x 0) * slaterOrbital 0 b (x 1)
    else slaterOrbital 0 a (x 0) * slaterGradient 0 b d (x 1)

private theorem productState_sobolev {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    SobolevVector (productState a b) := by
  have h₀ := slater_memLp 0 ha
  have h₁ := slater_memLp 0 hb
  let e : Configuration 2 ≃L[ℝ] Space × Space := ContinuousLinearEquiv.finTwoArrow ℝ Space
  have he : MeasurePreserving e := volume_preserving_finTwoArrow Space
  have heq (x) : e x = (x 0, x 1) := rfl
  refine ⟨fun _ => ?_, ?_, ?_⟩
  · simpa only [productState, Function.comp_def, heq] using
      (memLp_tensor h₀ h₁).comp_measurePreserving he
  · intro s i d
    fin_cases i
    · simpa [productState, Function.comp_def, heq] using
        (memLp_tensor (slaterGradient_memLp 0 ha d) h₁).comp_measurePreserving he
    · simpa [productState, Function.comp_def, heq] using
        (memLp_tensor h₀ (slaterGradient_memLp 0 hb d)).comp_measurePreserving he
  · intro s i d
    fin_cases i
    · have hd : e (direction 0 d) = (EuclideanSpace.single d 1,0) := by
        change (direction (N := 2) 0 d 0, direction (N := 2) 0 d 1) = _
        simp [direction]
      simpa [productState, Function.comp_def, heq] using
        ((slater_weakDerivative 0 ha d).tensor_left h₀ (slaterGradient_memLp 0 ha d) h₁).pullback
          e he hd
    · have hd : e (direction 1 d) = (0,EuclideanSpace.single d 1) := by
        change (direction (N := 2) 1 d 0, direction (N := 2) 1 d 1) = _
        simp [direction]
      simpa [productState, Function.comp_def, heq] using
        ((slater_weakDerivative 0 hb d).tensor_right h₁ (slaterGradient_memLp 0 hb d) h₀).pullback
          e he hd

private def spatialState : FormVector 2 :=
  sumForm (fun i : Fin 2 => if i = 0 then productState 2 (4/3) else productState (4/3) 2)

private theorem spatialState_sobolev : SobolevVector spatialState := by
  apply SobolevVector.sum
  intro i
  split <;> apply productState_sobolev <;> norm_num

/-- Unnormalized Chandrasekhar singlet, including both nonzero spin components. -/
def heChandrasekhar : FormVector 2 where
  value s := (scaleForm (singlet s) spatialState).value s
  gradient s := (scaleForm (singlet s) spatialState).gradient s

private def pairExp (a b : ℝ) (x : Configuration 2) :=
  Real.exp (-a * ‖x 0‖) * Real.exp (-b * ‖x 1‖)

private def combination (c d : ℝ) (x : Configuration 2) :=
  c * pairExp 2 (4/3) x + d * pairExp (4/3) 2 x

private theorem he_value (s : Spins 2) (x : Configuration 2) :
    heChandrasekhar.value s x = ↑(singlet s * combination 1 1 x) := by
  simp [heChandrasekhar, scaleForm, spatialState, sumForm, Fin.sum_univ_two, productState,
    slaterOrbital, radialPrimitive, combination, pairExp]

theorem heChandrasekhar_value (s : Spins 2) (x : Configuration 2) :
    heChandrasekhar.value s x = ↑((Real.exp (-2 * ‖x 0‖ - 4/3 * ‖x 1‖) +
      Real.exp (-(4/3) * ‖x 0‖ - 2 * ‖x 1‖)) * (((s 1).val : ℝ) - (s 0).val)) := by
  rw [he_value, mul_comm]
  simp [combination, pairExp, singlet, ← Real.exp_add, sub_eq_add_neg, neg_mul]

theorem heChandrasekhar_sobolev : SobolevFermion heChandrasekhar := by
  have h (s : Spins 2) := spatialState_sobolev.scale (singlet s)
  refine ⟨fun s => (h s).1 s, fun s => (h s).2.1 s, fun s => (h s).2.2 s, ?_⟩
  intro p s
  refine Eventually.of_forall fun x => ?_
  have hs : combination 1 1 (x ∘ p) = combination 1 1 x := by
    rcases two_perms p with rfl | rfl
    · rfl
    · simp [combination, pairExp, mul_comm, add_comm]
  rw [he_value, he_value, hs, singlet_perm]
  push_cast
  ring

private def rate (i : Fin 2) (a b : ℝ) := if i = 0 then a else b

private theorem he_gradient (s : Spins 2) (i : Fin 2) (d : Fin 3) (x : Configuration 2) :
    heChandrasekhar.gradient s i d x =
      ↑(-(singlet s * combination (rate i 2 (4/3)) (rate i (4/3) 2) x) * (x i d / ‖x i‖)) := by
  fin_cases i <;>
    simp [heChandrasekhar, scaleForm, spatialState, sumForm, Fin.sum_univ_two, productState,
      slaterOrbital, slaterGradient, radialSlope, radialPrimitive, combination, pairExp, rate] <;>
    ring

private theorem he_gradient_integral (s : Spins 2) (i : Fin 2) :
    (∑ d, ∫ x, ‖heChandrasekhar.gradient s i d x‖^2) =
      singlet s ^ 2 * ∫ x, combination (rate i 2 (4/3)) (rate i (4/3) 2) x ^ 2 := by
  rw [← integral_finsetSum _ (fun d _ => (heChandrasekhar_sobolev.2.1 s i d).norm.integrable_sq),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin 2 => (volume : Measure Space)) i 0] with x hx
  have hn := EuclideanSpace.norm_sq_eq (x i)
  simp only [Real.norm_eq_abs, sq_abs] at hn
  simp only [he_gradient, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq, div_pow,
    ← Finset.mul_sum, ← Finset.sum_div, ← hn, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)),
    mul_one]

/-- Each matrix element contains an integrability proof for use in the expansion
of the quadratic form, including the two Coulomb singularities. -/
private def MatrixElement (w : Configuration 2 → ℝ) (a b v : ℝ) : Prop :=
  Integrable (fun x => pairExp a b x / w x) ∧ (∫ x, pairExp a b x / w x) = v

private theorem exp_moment {a : ℝ} (ha : 0 < a) :
    (∫ x : Space, Real.exp (-a * ‖x‖)) = 8 * Real.pi / a^3 := by
  have h := space_moment 0 ha
  norm_num [Nat.factorial, ← neg_mul] at h
  rw [h]
  ring

private theorem exp_nuclear {a : ℝ} (ha : 0 < a) :
    (∫ x : Space, Real.exp (-a * ‖x‖) / ‖x‖) = 4 * Real.pi / a^2 := by
  simpa [Nat.factorial] using space_moment_div_norm 0 ha

private theorem exp_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Space => Real.exp (-a * ‖x‖)) :=
  Integrable.of_integral_ne_zero ((exp_moment ha).trans_ne (by positivity))

private theorem exp_nuclear_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Space => Real.exp (-a * ‖x‖) / ‖x‖) :=
  Integrable.of_integral_ne_zero ((exp_nuclear ha).trans_ne (by positivity))

private theorem product_element {w : Configuration 2 → ℝ} {a b : ℝ} (f g : Space → ℝ)
    (hf : Integrable f) (hg : Integrable g)
    (h : ∀ x, pairExp a b x / w x = f (x 0) * g (x 1)) :
    MatrixElement w a b ((∫ x, f x) * ∫ y, g y) := by
  have hp := volume_preserving_finTwoArrow Space
  have hi : Integrable (fun p : Space × Space => f p.1 * g p.2) := hf.mul_prod hg
  have he := hp.integral_comp' (fun p => f p.1 * g p.2)
  unfold MatrixElement
  simp_rw [h]
  exact ⟨(hp.integrable_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding).mpr hi,
    he.trans (integral_prod_mul f g)⟩

private theorem mass_element {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MatrixElement (fun _ => 1) a b ((8 * Real.pi / a^3) * (8 * Real.pi / b^3)) := by
  rw [← exp_moment ha, ← exp_moment hb]
  exact product_element _ _ (exp_integrable ha) (exp_integrable hb) fun _ => div_one _

private theorem nuclear_element {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Fin 2) :
    MatrixElement (fun x => ‖x i‖) a b
      ((8 * Real.pi / a^3) * (8 * Real.pi / b^3) * (rate i a b / 2)) := by
  fin_cases i
  · have e : (8 * Real.pi / a^3) * (8 * Real.pi / b^3) * (a / 2) =
        (4 * Real.pi / a^2) * (8 * Real.pi / b^3) := by field_simp; norm_num
    change MatrixElement (fun x => ‖x 0‖) a b
      ((8 * Real.pi / a^3) * (8 * Real.pi / b^3) * (a / 2))
    rw [e, ← exp_nuclear ha, ← exp_moment hb]
    exact product_element _ _ (exp_nuclear_integrable ha) (exp_integrable hb)
      fun x => by unfold pairExp; ring
  · have e : (8 * Real.pi / a^3) * (8 * Real.pi / b^3) * (b / 2) =
        (8 * Real.pi / a^3) * (4 * Real.pi / b^2) := by field_simp; norm_num
    change MatrixElement (fun x => ‖x 1‖) a b
      ((8 * Real.pi / a^3) * (8 * Real.pi / b^3) * (b / 2))
    rw [e, ← exp_moment ha, ← exp_nuclear hb]
    exact product_element _ _ (exp_integrable ha) (exp_nuclear_integrable hb)
      fun x => by unfold pairExp; ring

private theorem coulomb_element {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    MatrixElement (fun x => ‖x 0 - x 1‖) a b
      ((4 * Real.pi)^2 * ↑(triangular 1 2 a b + triangular 1 2 b a)) := by
  let f := fun p : Space × Space =>
    radialPrimitive 0 a ‖p.1‖ * radialPrimitive 0 b ‖p.2‖ / ‖p.1-p.2‖
  have hi : Integrable f :=
    integrable_space_repulsion 0 0 (by exact_mod_cast ha) (by exact_mod_cast hb)
  have hp := volume_preserving_finTwoArrow Space
  have he : (fun x => pairExp a b x / ‖x 0 - x 1‖) = f ∘ MeasurableEquiv.finTwoArrow := by
    funext x
    change _ = radialPrimitive 0 a ‖x 0‖ * radialPrimitive 0 b ‖x 1‖ / ‖x 0-x 1‖
    simp [pairExp, radialPrimitive]
  unfold MatrixElement
  rw [he]
  exact ⟨(hp.integrable_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding).mpr hi,
    (hp.integral_comp' f).trans ((integral_prod _ hi).trans (space_repulsion 0 0 ha hb))⟩

private theorem pairExp_mul (a b c d : ℝ) (x : Configuration 2) :
    pairExp a b x * pairExp c d x = pairExp (a+c) (b+d) x := by
  unfold pairExp
  simp only [← Real.exp_add]
  congr 1
  ring

private theorem combination_integral (c d : ℝ) {w : Configuration 2 → ℝ} {u v z : ℝ}
    (h₀ : MatrixElement w 4 (8/3) u)
    (h₁ : MatrixElement w (10/3) (10/3) v)
    (h₂ : MatrixElement w (8/3) 4 z) :
    (∫ x, combination c d x ^ 2 / w x) = c^2 * u + (2*c*d) * v + d^2 * z := by
  have e (x : Configuration 2) : combination c d x ^ 2 / w x =
      c^2 * (pairExp 4 (8/3) x / w x) + (2*c*d) * (pairExp (10/3) (10/3) x / w x) +
        d^2 * (pairExp (8/3) 4 x / w x) := by
    have e₀ := pairExp_mul 2 (4/3) 2 (4/3) x
    have e₁ := pairExp_mul 2 (4/3) (4/3) 2 x
    have e₂ := pairExp_mul (4/3) 2 (4/3) 2 x
    norm_num at e₀ e₁ e₂
    rw [← e₀, ← e₁, ← e₂]
    unfold combination
    ring
  simp_rw [e]
  rw [integral_add ((h₀.1.const_mul _).fun_add (h₁.1.const_mul _)) (h₂.1.const_mul _),
    integral_add (h₀.1.const_mul _) (h₁.1.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, h₀.2, h₁.2, h₂.2]

private theorem combination_mass (c d : ℝ) :
    (∫ x, combination c d x ^ 2) =
      (27/512 * (c^2+d^2) + 2*729/15625 * c*d) * Real.pi^2 := by
  have h := combination_integral c d
    (mass_element (by norm_num) (by norm_num))
    (mass_element (by norm_num) (by norm_num))
    (mass_element (by norm_num) (by norm_num))
  simp only [div_one] at h
  rw [h]
  ring

private theorem combination_nuclear (i : Fin 2) :
    (∫ x, combination 1 1 x ^ 2 / ‖x i‖) = 265041/800000 * Real.pi^2 := by
  rw [combination_integral 1 1
    (nuclear_element (by norm_num) (by norm_num) i)
    (nuclear_element (by norm_num) (by norm_num) i)
    (nuclear_element (by norm_num) (by norm_num) i)]
  fin_cases i <;> simp [rate] <;> ring

private theorem combination_repulsion :
    (∫ x, combination 1 1 x ^ 2 / ‖x 0 - x 1‖) = 8073/40000 * Real.pi^2 := by
  have h₀ := coulomb_element (a := 4) (b := 8/3) (by norm_num) (by norm_num)
  have h₁ := coulomb_element (a := 10/3) (b := 10/3) (by norm_num) (by norm_num)
  have h₂ := coulomb_element (a := 8/3) (b := 4) (by norm_num) (by norm_num)
  norm_num [triangular, List.range_succ, Nat.choose, moment, Nat.factorial] at h₀ h₁ h₂
  rw [combination_integral 1 1 h₀ h₁ h₂]
  ring


private theorem he_norm (s : Spins 2) (x : Configuration 2) :
    ‖heChandrasekhar.value s x‖^2 = singlet s ^ 2 * combination 1 1 x ^ 2 := by
  rw [he_value, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]

private theorem he_kinetic (s : Spins 2) (i : Fin 2) :
    (∑ d, ∫ x, ‖heChandrasekhar.gradient s i d x‖^2) =
      singlet s ^ 2 * (1107039/2000000 * Real.pi^2) := by
  rw [he_gradient_integral, combination_mass]
  congr 1
  fin_cases i <;> simp [rate] <;> ring

private theorem he_nuclear (s : Spins 2) (i : Fin 2) :
    (∫ x, ‖heChandrasekhar.value s x‖^2 / ‖x i‖) =
      singlet s ^ 2 * (265041/800000 * Real.pi^2) := by
  simp_rw [he_norm, mul_div_assoc (singlet s ^ 2), integral_const_mul, combination_nuclear]

private theorem he_repulsion (s : Spins 2) :
    (∫ x, ‖heChandrasekhar.value s x‖^2 / ‖x 0-x 1‖) =
      singlet s ^ 2 * (8073/40000 * Real.pi^2) := by
  simp_rw [he_norm, mul_div_assoc (singlet s ^ 2), integral_const_mul, combination_repulsion]

theorem heChandrasekhar_mass :
    formMass heChandrasekhar = 795123/2000000 * Real.pi^2 := by
  simp only [formMass, he_norm, integral_const_mul, ← Finset.sum_mul, singlet_norm, combination_mass]
  ring

theorem heChandrasekhar_mass_pos : 0 < formMass heChandrasekhar := by
  rw [heChandrasekhar_mass]
  positivity

theorem heChandrasekhar_energy :
    formEnergy 2 heChandrasekhar = -(1139721/1000000) * Real.pi^2 := by
  simp only [formEnergy, Fin.sum_univ_two, he_kinetic, he_nuclear, he_repulsion,
    Finset.sum_add_distrib, ← Finset.sum_mul, singlet_norm]
  norm_num [← Finset.sum_mul, singlet_norm]
  ring

theorem heChandrasekhar_quotient :
    formEnergy 2 heChandrasekhar / formMass heChandrasekhar =
      -(759814/265041 : ℝ) := by
  rw [heChandrasekhar_energy, heChandrasekhar_mass]
  field_simp [Real.pi_ne_zero]
  norm_num

theorem real_he_chandrasekhar_exact :
    W4Ionization.RealHamiltonian.E 2 2 ≤ -(759814/265041 : ℝ) := by
  rw [E_eq_variational, ← heChandrasekhar_quotient, le_div_iff₀ heChandrasekhar_mass_pos]
  exact heChandrasekhar_sobolev.energy_mul_mass_le (by positivity)

theorem heChandrasekhar_quotient_lt :
    formEnergy 2 heChandrasekhar / formMass heChandrasekhar < -(143/50 : ℝ) := by
  rw [heChandrasekhar_quotient]
  norm_num

theorem real_he_chandrasekhar_upper :
    W4Ionization.RealHamiltonian.E 2 2 ≤ -(143/50 : ℝ) :=
  (real_he_chandrasekhar_exact.trans_lt (by norm_num)).le

end
end W4Ionization.Unconditional

