module

public import FormalChemResearch.UniversalIonization.Hamiltonian.Sector

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.RealHamiltonian

open OAI.CoulombAtom MeasureTheory Filter Metric
open scoped ContDiff InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000

private lemma radial {b : ℝ} (hb : 0 < b) :
    0 < (∫ x : Space, Real.exp (-(2*b*‖x‖))) ∧
    (∫ x : Space, Real.exp (-(2*b*‖x‖)) / ‖x‖) =
      b * ∫ x : Space, Real.exp (-(2*b*‖x‖)) := by
  have m := integral_fun_norm_addHaar (volume : Measure Space)
    (fun r => Real.exp (-(2*b*r)))
  have n := integral_fun_norm_addHaar (volume : Measure Space)
    (fun r => Real.exp (-(2*b*r)) / r)
  have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num)
    (r := 2*b) (by positivity)
  have h3 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (by norm_num)
    (r := 2*b) (by positivity)
  norm_num [Space, smul_eq_mul] at m n
  have g2 : Real.Gamma 2 = 1 := by
    convert Real.Gamma_nat_eq_factorial 1 using 1 <;> norm_num [Nat.factorial]
  have g3 : Real.Gamma 3 = 2 := by
    convert Real.Gamma_nat_eq_factorial 2 using 1 <;> norm_num [Nat.factorial]
  norm_num [g2, g3, Real.rpow_two, Real.rpow_natCast, Real.rpow_ofNat] at h2 h3
  have e : (∫ r : ℝ in Set.Ioi 0, r ^ 2 * (Real.exp (-(2*b*r)) / r)) =
      ∫ r : ℝ in Set.Ioi 0, r * Real.exp (-(2*b*r)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : 0 < r := hr
    field_simp
  rw [e, h2] at n
  rw [h3] at m
  rw [m, n]
  have hv : 0 < (volume : Measure Space).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  constructor
  · positivity
  · field_simp

variable {N : ℕ} {b : ℝ}

def orbital (b : ℝ) (x : Configuration N) := Real.exp (-b * ∑ i, ‖x i‖)

private lemma orb_lip (hb : 0 < b) :
    LipschitzWith ⟨b*N, by positivity⟩ (orbital (N := N) b) := by
  have aux (x y : Configuration N) : orbital b x - orbital b y ≤ b*N * dist x y := by
    let u := -b * ∑ i, ‖x i‖
    let v := -b * ∑ i, ‖y i‖
    have h : u - v ≤ b*N * dist x y := by
      have hh : ∑ i, (‖y i‖ - ‖x i‖) ≤ ∑ _ : Fin N, dist x y := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [dist_comm x y, dist_eq_norm]
        exact (norm_sub_norm_le _ _).trans (norm_le_pi_norm (y - x) i)
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hh
      dsimp [u,v]
      nlinarith [mul_le_mul_of_nonneg_left hh hb.le]
    have hu : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, add_sub_cancel] at ht
    change Real.exp u - Real.exp v ≤ _
    nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos u).le,
      mul_le_mul_of_nonneg_right hu (show 0 ≤ b*N * dist x y by positivity)]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, aux x y⟩
  change -(b*N * dist x y) ≤ _
  have hy := aux y x
  rw [dist_comm] at hy
  linarith

private lemma orb_diff (x : Configuration N) (hx : ∀ i, x i ≠ 0) (i : Fin N) (a : Fin 3) :
    lineDeriv ℝ (orbital b) x (direction i a) =
      orbital b x * (-b * (x i a / ‖x i‖)) := by
  have d (j : Fin N) : HasDerivAt (fun t : ℝ => ‖x j + t • direction i a j‖)
      (⟪x j, direction i a j⟫_ℝ / ‖x j‖) 0 := by
    have h : HasDerivAt (fun t : ℝ => x j + t • direction i a j) (direction i a j) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (direction i a j)).const_add (x j))
    have hh := h.norm_sq.sqrt (by simp [hx j])
    simpa [Real.sqrt_sq, norm_nonneg, mul_div_mul_left] using hh
  have hh := ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => d j)).const_mul (-b)).exp
  apply HasLineDerivAt.lineDeriv
  unfold HasLineDerivAt
  simpa [orbital, direction, Pi.single_apply, apply_ite, EuclideanSpace.inner_single_right,
    ite_div] using hh

private lemma orb_sq (x : Configuration N) :
    orbital b x ^ 2 = ∏ i, Real.exp (-(2*b*‖x i‖)) := by
  rw [orbital, sq, ← Real.exp_add, ← Real.exp_sum]
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
  congr 1
  ring

private lemma orb_mass (hb : 0 < b) (N : ℕ) :
    0 < ∫ x : Configuration N, orbital b x ^ 2 := by
  simp_rw [orb_sq]
  rw [integral_fintype_prod_volume_eq_pow (fun y : Space => Real.exp (-(2*b*‖y‖)))]
  exact pow_pos (radial hb).1 _

private lemma orb_nuc (hb : 0 < b) (i : Fin N) :
    (∫ x : Configuration N, orbital b x ^ 2 / ‖x i‖) =
      b * ∫ x : Configuration N, orbital b x ^ 2 := by
  let f := fun y : Space => Real.exp (-(2*b*‖y‖))
  let g := fun j : Fin N => fun y : Space => f y * (if j = i then ‖y‖⁻¹ else 1)
  have hg (x : Configuration N) : orbital b x ^ 2 / ‖x i‖ = ∏ j, g j (x j) := by
    simp only [orb_sq, g, f, Finset.prod_mul_distrib, div_eq_mul_inv]
    simp
  have hi (j : Fin N) : (∫ y, g j y) = (if j = i then b else 1) * ∫ y, f y := by
    by_cases h : j = i
    · simpa [g, f, h, div_eq_mul_inv] using (radial hb).2
    · simp [g,h]
  simp_rw [hg, orb_sq]
  rw [integral_fintype_prod_volume_eq_prod g,
    integral_fintype_prod_volume_eq_pow (ι := Fin N) f]
  simp only [hi, Finset.prod_mul_distrib]
  simp

def trial (b : ℝ) (c : Spins N → ℝ) : FormVector N where
  value s x := ↑(c s * orbital b x)
  gradient s i a x := ↑(c s * (orbital b x * (-b * (x i a / ‖x i‖))))

private lemma trial_sq (c : Spins N → ℝ) (s : Spins N) (x : Configuration N) :
    ‖(trial b c).value s x‖ ^ 2 = c s ^ 2 * orbital b x ^ 2 := by
  simp [trial, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]

private lemma trial_grad (c : Spins N → ℝ) (s : Spins N) (i : Fin N)
    (x : Configuration N) (hx : x i ≠ 0) :
    ∑ a, ‖(trial b c).gradient s i a x‖ ^ 2 =
      b^2 * ‖(trial b c).value s x‖ ^ 2 := by
  have hn := EuclideanSpace.norm_sq_eq (x i)
  simp only [Real.norm_eq_abs, sq_abs] at hn
  simp only [trial, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq, div_pow,
    ← Finset.mul_sum, ← Finset.sum_div, ← hn, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]
  ring

private lemma ae_ne (N : ℕ) : ∀ᵐ x : Configuration N, ∀ i, x i ≠ 0 :=
  ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin N => (volume : Measure Space)) i 0

private lemma trial_sobolev (hb : 0 < b) (c : Spins N → ℝ)
    (hc : ∀ (p : Equiv.Perm (Fin N)) s, c (s ∘ p) = (p.sign : ℤ) * c s) :
    SobolevFermion (trial b c) := by
  have hL := orb_lip (N := N) hb
  have hm : Integrable (fun x : Configuration N => orbital b x ^ 2) :=
    Classical.byContradiction fun h => (orb_mass hb N).ne' (integral_undef h)
  have hv (s : Spins N) : MemLp ((trial b c).value s) 2 := by
    apply (memLp_two_iff_integrable_sq_norm (f := (trial b c).value s)
      (Complex.continuous_ofReal.comp (continuous_const.mul hL.continuous)).aestronglyMeasurable).mpr
    simp_rw [trial_sq]
    exact hm.const_mul _
  refine ⟨hv, ?_, ?_, ?_⟩
  · intro s i a
    apply (memLp_two_iff_integrable_sq_norm (by unfold trial orbital; dsimp; fun_prop)).mpr
    apply Integrable.mono_nonneg ((hv s).norm.integrable_sq.const_mul (b^2))
      (by unfold trial orbital; dsimp; fun_prop) (Eventually.of_forall fun _ => sq_nonneg _)
    filter_upwards [ae_ne N] with x hx
    rw [← trial_grad c s i x (hx i)]
    exact Finset.single_le_sum (f := fun a => ‖(trial b c).gradient s i a x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  · intro s i a φ hφ hφc
    obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by simp)
    have hw := hL.integral_lineDeriv_mul_eq hD hφc (direction i a) (μ := volume)
    simp only [lineDeriv_neg, neg_mul, integral_neg] at hw
    have hd : (∫ x, orbital b x * lineDeriv ℝ φ x (direction i a)) =
        -(∫ x, orbital b x * (-b * (x i a / ‖x i‖)) * φ x) := by
      rw [← neg_eq_iff_eq_neg, integral_congr_ae (Eventually.of_forall fun x => mul_comm (orbital b x) (lineDeriv ℝ φ x (direction i a))), ← hw]
      apply integral_congr_ae
      filter_upwards [ae_ne N] with x hx
      rw [orb_diff x hx]
    simp only [trial, ← Complex.ofReal_mul, mul_assoc (c s), integral_complex_ofReal,
      integral_const_mul, hd, mul_neg, Complex.ofReal_neg]
  · intro p s
    refine Eventually.of_forall fun x => ?_
    simp only [trial, orbital, Function.comp_apply, hc, Equiv.sum_comp p (fun j => ‖x j‖)]
    push_cast
    ring

theorem exponential_trial (hb : 0 < b) (c : Spins N → ℝ)
    (hc : ∀ (p : Equiv.Perm (Fin N)) s, c (s ∘ p) = (p.sign : ℤ) * c s)
    (hp : ∃ s, c s ≠ 0) :
    ∃ (ψ : FormVector N) (k : ℝ), FormAdmissible ψ ∧ 0 < k ∧
      (∀ s x, ψ.value s x = ↑(k * c s * Real.exp (-b * ∑ i, ‖x i‖))) ∧
      (∀ s i, (∑ a, ∫ x, ‖ψ.gradient s i a x‖ ^ 2) =
        b^2 * ∫ x, ‖ψ.value s x‖ ^ 2) ∧
      ∀ s i, (∫ x, ‖ψ.value s x‖ ^ 2 / ‖x i‖) = b * ∫ x, ‖ψ.value s x‖ ^ 2 := by
  have hm : 0 < formMass (trial b c) := by
    unfold formMass
    simp_rw [trial_sq, integral_const_mul]
    obtain ⟨s,hs⟩ := hp
    exact Finset.sum_pos' (fun _ _ => mul_nonneg (sq_nonneg _) (orb_mass hb N).le)
      ⟨s, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero hs) (orb_mass hb N)⟩
  let k := (Real.sqrt (formMass (trial b c)))⁻¹
  let ψ := scaleForm k (trial b c)
  have hn : formMass ψ = 1 := by
    rw [formMass_scale, show k^2 = (formMass (trial b c))⁻¹ by
      unfold k; rw [inv_pow, Real.sq_sqrt hm.le], inv_mul_cancel₀ hm.ne']
  have hd := ((trial_sobolev hb c hc).scale k).admissible hn
  refine ⟨ψ, k, hd, by unfold k; positivity, ?_, ?_, ?_⟩
  · intro s x
    simp [ψ, scaleForm, trial, orbital, mul_assoc]
  · intro s i
    rw [← integral_finsetSum _ (fun a _ => (hd.2.1 s i a).norm.integrable_sq),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_ne N] with x hx
    simp only [ψ, scaleForm, scaled_norm_sq, ← Finset.mul_sum, trial_grad c s i x (hx i)]
    ring
  · intro s i
    simp only [ψ, scaleForm, scaled_norm_sq, trial_sq, mul_div_assoc, integral_const_mul,
      orb_nuc hb i]
    ring

theorem real_hydrogenic_trial (Z : ℕ) (hZ : 1 ≤ Z) :
    ∃ (ψ : FormVector 1) (k : ℝ) (hd : FormAdmissible ψ), 0 < k ∧
      (∀ s x, ψ.value s x = ↑(k * Real.exp (-(Z : ℝ) * ‖x 0‖))) ∧
      ‖fermionGraphValue 1 (admissibleGraph ψ hd)‖ ^ 2 = 1 ∧
      formEnergy Z ψ = -(Z : ℝ)^2 / 2 := by
  have hz : 0 < (Z : ℝ) := by exact_mod_cast hZ
  obtain ⟨ψ, k, hd, hk, hv, hg, hn⟩ := exponential_trial hz (fun _ : Spins 1 => 1)
    (by intro p s; rw [Subsingleton.elim p 1]; simp) ⟨fun _ => 0, one_ne_zero⟩
  refine ⟨ψ, k, hd, hk, ?_, admissibleGraph_norm ψ hd, ?_⟩
  · simpa only [mul_one, Fin.sum_univ_one] using hv
  · have hm := hd.2.2.2.2.1
    simp only [formEnergy, Fin.sum_univ_one, hg, hn, lt_self_iff_false, ite_false,
      Finset.sum_const_zero, ← Finset.mul_sum, hm]
    ring

theorem real_hydrogenic_energy_eq (Z : ℕ) (hZ : 1 ≤ Z) :
    E Z 1 = -(Z : ℝ)^2 / 2 := by
  have hz := Nat.cast_nonneg (α := ℝ) Z
  obtain ⟨ψ, _, hd, _, _, _, he⟩ := real_hydrogenic_trial Z hZ
  rw [E_eq_variational]
  apply le_antisymm
  · exact (energy_le_form hz hd).trans_eq he
  · rw [energy, ite_eq_right one_ne_zero]
    refine le_csInf ⟨_, ψ, hd, rfl⟩ ?_
    rintro _ ⟨φ,hφ,rfl⟩
    simpa using formEnergy_lower_bound hz hφ

theorem real_he_plus_energy : E 2 1 = -2 := by
  rw [real_hydrogenic_energy_eq 2 (by decide)]
  norm_num

end
end AtomicIonization.RealHamiltonian
