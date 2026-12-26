module

public import FormalChemResearch.PerdewSunFx.Sharp.Energy
public import FormalChemResearch.PerdewSunFx.Marginal
public import FormalChemResearch.PerdewSunFx.N2

public section

namespace FormalChemResearch.PerdewSunFx.Sharp

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open FormalChem.QuantumChemistry.CoordinateScaling
open MeasureTheory
noncomputable section

abbrev Pair := Fin 2 → Space → ℂ

@[expose] def Filled (u : Pair) := Pauli u (fun _ => 1)

variable {u : Pair}

theorem orbital_int (h : Filled u) (i : Fin 2) : Integrable (fun x => ‖u i x‖^2) := by
  simpa [sq] using (h.transition i i).norm

theorem orbital_mass (h : Filled u) (i : Fin 2) : (∫ x, ‖u i x‖^2) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq] using h.gram i i

theorem pair_int (h : Filled u) : Integrable (density u) :=
  integrable_finsetSum _ (fun i _ => orbital_int h i)

theorem pair_mass (h : Filled u) : (∫ x, density u x) = 2 := by
  unfold density
  rw [integral_finsetSum _ (fun i _ => orbital_int h i)]
  norm_num [orbital_mass h]

@[expose] def polarization (u : Pair) (x : Space) : Fin 3 → ℝ :=
  let z := u 0 x * star (u 1 x)
  ![2 * z.re, 2 * z.im, ‖u 0 x‖^2 - ‖u 1 x‖^2]

theorem polarization_int (h : Filled u) (i : Fin 3) :
    Integrable (fun x => polarization u x i) := by
  fin_cases i
  · exact (h.transition 0 1).re.const_mul 2
  · exact (h.transition 0 1).im.const_mul 2
  · exact (orbital_int h 0).sub (orbital_int h 1)

theorem polarization_mean (h : Filled u) (i : Fin 3) :
    (∫ x, polarization u x i) = 0 := by
  fin_cases i
  · change (∫ x, 2 * RCLike.re (u 0 x * star (u 1 x))) = 0
    rw [integral_const_mul, integral_re (h.transition 0 1), h.gram]
    simp
  · change (∫ x, 2 * RCLike.im (u 0 x * star (u 1 x))) = 0
    rw [integral_const_mul, integral_im (h.transition 0 1), h.gram]
    simp
  · change (∫ x, ‖u 0 x‖^2 - ‖u 1 x‖^2) = 0
    rw [integral_sub (orbital_int h 0) (orbital_int h 1), orbital_mass h, orbital_mass h, sub_self]

theorem polarization_identity (u : Pair) (x y : Space) :
    hole u (x,y) = (density u x * density u y + polarization u x ⬝ᵥ polarization u y) / 2 := by
  simp [hole, exchangeKernel, density, polarization, dotProduct, Fin.sum_univ_three,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem polarization_length (u : Pair) (x : Space) :
    ∑ i, polarization u x i ^ 2 = density u x ^ 2 := by
  have h := polarization_identity u x x
  rw [hole, kernel_diagonal, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  simp only [dotProduct, ← sq] at h
  linarith

theorem fock_pairing (h : Filled u) (hd : FiniteEnergy (density u)) :
    -fockExchange u = ∫ p : Pairs, interaction p.1 p.2 * hole u p := by
  have hi : Integrable (fun p : Pairs => interaction p.1 p.2 * hole u p) := by
    have hm : Measurable (fun p : Pairs => interaction p.1 p.2) := by unfold interaction; fun_prop
    apply Integrable.mono_nonneg hd (hm.aestronglyMeasurable.mul h.hole_integrable.aestronglyMeasurable)
    · exact .of_forall fun p => mul_nonneg (by unfold interaction; positivity) (sq_nonneg _)
    · exact .of_forall fun p => mul_le_mul_of_nonneg_left (hole_le u p)
        (by unfold interaction; positivity)
  unfold fockExchange coulombPair
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi, neg_div, neg_neg, ← integral_div]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [← integral_div]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  simp only [interaction, hole]
  ring

theorem polarized_energy (h : Filled u) (hd : FiniteEnergy (density u)) :
    -fockExchange u = 1/2 * pairing (density u) (density u) +
      1/2 * ∑ i, pairing (fun x => polarization u x i) (fun x => polarization u x i) := by
  have hi (i) := signed_energy_of_bound hd (polarization_int h i)
    (fun x => coord_le (density_nonneg u x) (polarization_length u x) i)
  rw [fock_pairing h hd]
  unfold pairing
  unfold FiniteEnergy at hi hd
  rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hd.const_mul _) ((integrable_finsetSum _
      (fun i _ => hi i)).const_mul _)]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  rcases p with ⟨x,y⟩
  dsimp only
  rw [polarization_identity, ← Finset.mul_sum, dotProduct]
  ring

theorem pair_bound (h : Filled u) (hm : Integrable fun x => density u x ^ (4/3 : ℝ))
    {C : ℝ} (hc : UnitBound C) (hc0 : 0 ≤ C) :
    -fockExchange u ≤ C * moment (density u) := by
  have hn := density_nonneg u
  have hi := pair_int h
  have hd := energy_finite _ hn hi hm
  obtain ⟨g,he,hg,hgi,hgm,hgs⟩ := balance _ _ hn hi (pair_mass h)
    (polarization_length u) (polarization_int h) (polarization_mean h)
  rw [polarized_energy h hd, ← rotated _ _ _ hn hi hd hg (polarization_length u)
    hgi (polarization_int h) he]
  exact six _ (fun i x => g x i) hn hi (pair_mass h) hm hg hgi hgm hgs hc hc0

end
end FormalChemResearch.PerdewSunFx.Sharp
