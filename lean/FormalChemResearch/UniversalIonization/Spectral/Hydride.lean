module

public import FormalChemResearch.UniversalIonization.Spectral.RealHeTrial
public import FormalChemResearch.UniversalIonization.Hamiltonian.Hydrogenic
public import FormalChemResearch.UniversalIonization.Hamiltonian.Lieb

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Hydride
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian SecondPeriod.SlaterTrials
noncomputable section

/- Use the symmetric exponential pair with rates 1 and 1/4.
The mass, kinetic and Coulomb integrals are unnormalized. -/
def spatialState : FormVector 2 :=
  sumForm (fun i : Fin 2 => if i = 0 then productState 1 (1/4) else productState (1/4) 1)

private theorem spatialState_sobolev : SobolevVector spatialState := by
  apply SobolevVector.sum
  intro i
  split <;> apply productState_sobolev <;> norm_num

def trial : FormVector 2 where
  value s := (scaleForm (AtomicIonization.Unconditional.singlet s) spatialState).value s
  gradient s := (scaleForm (AtomicIonization.Unconditional.singlet s) spatialState).gradient s

def combination (c d : ℝ) (x : Configuration 2) :=
  c * pairExp 1 (1/4) x + d * pairExp (1/4) 1 x

private theorem he_value (s : Spins 2) (x : Configuration 2) :
    trial.value s x = ↑(AtomicIonization.Unconditional.singlet s * combination 1 1 x) := by
  simp [trial, scaleForm, spatialState, sumForm, Fin.sum_univ_two, productState,
    slaterOrbital, radialPrimitive, combination, pairExp]

theorem trial_sobolev : SobolevFermion trial := by
  have h (s : Spins 2) := spatialState_sobolev.scale (AtomicIonization.Unconditional.singlet s)
  refine ⟨fun s => (h s).1 s, fun s => (h s).2.1 s, fun s => (h s).2.2 s, ?_⟩
  intro p s
  refine Eventually.of_forall fun x => ?_
  have hs : combination 1 1 (x ∘ p) = combination 1 1 x := by
    rcases two_perms p with rfl | rfl
    · rfl
    · simp [combination, pairExp, mul_comm, add_comm]
  rw [he_value, he_value, hs, AtomicIonization.Unconditional.singlet_perm]
  push_cast
  ring

private theorem he_gradient (s : Spins 2) (i : Fin 2) (d : Fin 3) (x : Configuration 2) :
    trial.gradient s i d x =
      ↑(-(AtomicIonization.Unconditional.singlet s * combination (rate i 1 (1/4)) (rate i (1/4) 1) x) * (x i d / ‖x i‖)) := by
  fin_cases i <;>
    simp [trial, scaleForm, spatialState, sumForm, Fin.sum_univ_two, productState,
      slaterOrbital, slaterGradient, radialSlope, radialPrimitive, combination, pairExp, rate] <;>
    ring

private theorem he_gradient_integral (s : Spins 2) (i : Fin 2) :
    (∑ d, ∫ x, ‖trial.gradient s i d x‖^2) =
      AtomicIonization.Unconditional.singlet s ^ 2 * ∫ x, combination (rate i 1 (1/4)) (rate i (1/4) 1) x ^ 2 := by
  rw [← integral_finsetSum _ (fun d _ => (trial_sobolev.2.1 s i d).norm.integrable_sq),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin 2 => (volume : Measure Space)) i 0] with x hx
  have hn := EuclideanSpace.norm_sq_eq (x i)
  simp only [Real.norm_eq_abs, sq_abs] at hn
  simp only [he_gradient, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq, div_pow,
    ← Finset.mul_sum, ← Finset.sum_div, ← hn, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)),
    mul_one]

private theorem combination_integral (c d : ℝ) {w : Configuration 2 → ℝ} {u v z : ℝ}
    (h₀ : MatrixElement w 2 (1/2) u)
    (h₁ : MatrixElement w (5/4) (5/4) v)
    (h₂ : MatrixElement w (1/2) 2 z) :
    (∫ x, combination c d x ^ 2 / w x) = c^2 * u + (2*c*d) * v + d^2 * z := by
  have e (x : Configuration 2) : combination c d x ^ 2 / w x =
      c^2 * (pairExp 2 (1/2) x / w x) + (2*c*d) * (pairExp (5/4) (5/4) x / w x) +
        d^2 * (pairExp (1/2) 2 x / w x) := by
    have e₀ := pairExp_mul 1 (1/4) 1 (1/4) x
    have e₁ := pairExp_mul 1 (1/4) (1/4) 1 x
    have e₂ := pairExp_mul (1/4) 1 (1/4) 1 x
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
      (64 * (c^2+d^2) + 2*262144/15625 * c*d) * Real.pi^2 := by
  have h := combination_integral c d
    (mass_element (by norm_num) (by norm_num))
    (mass_element (by norm_num) (by norm_num))
    (mass_element (by norm_num) (by norm_num))
  simp only [div_one] at h
  rw [h]
  ring

private theorem combination_nuclear (i : Fin 2) :
    (∫ x, combination 1 1 x ^ 2 / ‖x i‖) = 315536/3125 * Real.pi^2 := by
  rw [combination_integral 1 1
    (nuclear_element (by norm_num) (by norm_num) i)
    (nuclear_element (by norm_num) (by norm_num) i)
    (nuclear_element (by norm_num) (by norm_num) i)]
  fin_cases i <;> simp [rate] <;> ring

private theorem combination_repulsion :
    (∫ x, combination 1 1 x ^ 2 / ‖x 0 - x 1‖) = 26752/625 * Real.pi^2 := by
  have h₀ := coulomb_element (a := 2) (b := 1/2) (by norm_num) (by norm_num)
  have h₁ := coulomb_element (a := 5/4) (b := 5/4) (by norm_num) (by norm_num)
  have h₂ := coulomb_element (a := 1/2) (b := 2) (by norm_num) (by norm_num)
  norm_num [triangular, List.range_succ, Nat.choose, moment, Nat.factorial] at h₀ h₁ h₂
  rw [combination_integral 1 1 h₀ h₁ h₂]
  ring


private theorem he_norm (s : Spins 2) (x : Configuration 2) :
    ‖trial.value s x‖^2 = AtomicIonization.Unconditional.singlet s ^ 2 * combination 1 1 x ^ 2 := by
  rw [he_value, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]

private theorem he_kinetic (s : Spins 2) (i : Fin 2) :
    (∑ d, ∫ x, ‖trial.gradient s i d x‖^2) =
      AtomicIonization.Unconditional.singlet s ^ 2 * (1193572/15625 * Real.pi^2) := by
  rw [he_gradient_integral, combination_mass]
  congr 1
  fin_cases i <;> simp [rate] <;> ring

private theorem he_nuclear (s : Spins 2) (i : Fin 2) :
    (∫ x, ‖trial.value s x‖^2 / ‖x i‖) =
      AtomicIonization.Unconditional.singlet s ^ 2 * (315536/3125 * Real.pi^2) := by
  simp_rw [he_norm, mul_div_assoc (AtomicIonization.Unconditional.singlet s ^ 2), integral_const_mul, combination_nuclear]

private theorem he_repulsion (s : Spins 2) :
    (∫ x, ‖trial.value s x‖^2 / ‖x 0-x 1‖) =
      AtomicIonization.Unconditional.singlet s ^ 2 * (26752/625 * Real.pi^2) := by
  simp_rw [he_norm, mul_div_assoc (AtomicIonization.Unconditional.singlet s ^ 2), integral_const_mul, combination_repulsion]

theorem trial_mass :
    formMass trial = 5048576/15625 * Real.pi^2 := by
  simp only [formMass, he_norm, integral_const_mul, ← Finset.sum_mul, AtomicIonization.Unconditional.singlet_norm, combination_mass]
  ring

theorem trial_mass_pos : 0 < formMass trial := by
  rw [trial_mass]
  positivity

theorem trial_energy :
    formEnergy 1 trial = -(2585976/15625) * Real.pi^2 := by
  simp only [formEnergy, Fin.sum_univ_two, he_kinetic, he_nuclear, he_repulsion,
    Finset.sum_add_distrib, ← Finset.sum_mul, AtomicIonization.Unconditional.singlet_norm]
  norm_num [← Finset.sum_mul, AtomicIonization.Unconditional.singlet_norm]
  ring


theorem binds : E 1 2 < E 1 1 := by
  rw [real_hydrogenic_energy_eq 1 le_rfl, E_eq_variational]
  have h := trial_sobolev.energy_mul_mass_le (show (0 : ℝ) ≤ 1 by norm_num)
  rw [trial_energy, trial_mass] at h
  norm_num
  apply lt_of_mul_lt_mul_right _ trial_mass_pos.le
  rw [trial_mass]
  linarith only [h, sq_pos_of_pos Real.pi_pos]

theorem exact_two : E 1 2 < E 1 1 ∧ ∀ N : ℕ, 3 ≤ N →
    E 1 N = E 1 (N-1) ∧ ¬ HasEigenLeThreshold 1 N :=
  ⟨binds, fun N hn => real_lieb_bound 1 N le_rfl (by norm_num; omega)⟩

end
end AtomicIonization.Unconditional.Hydride
