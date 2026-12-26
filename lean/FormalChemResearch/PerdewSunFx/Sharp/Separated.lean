module

public import FormalChemResearch.PerdewSunFx.Sharp.Variation
public import Mathlib.MeasureTheory.Function.L2Space

public section

namespace FormalChemResearch.PerdewSunFx.Sharp

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory Filter Set
open scoped Topology

noncomputable section
set_option maxHeartbeats 900000

open scoped ComplexConjugate
open FormalChem.QuantumChemistry.CoordinateScaling (fockExchange)

private theorem disjoint_pair (f g : Space → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hdis : ∀ x, f x = 0 ∨ g x = 0)
    (hfi : Integrable f) (hgi : Integrable g) (hfm : ∫ x, f x = 1) (hgm : ∫ x, g x = 1)
    (hI : Integrable (fun x => (f x + g x) ^ (4/3 : ℝ))) :
    ∃ γ : Pair, Filled γ ∧ (∀ i, MemLp (γ i) 2 volume) ∧
      density γ = (fun x => f x + g x) ∧
      -fockExchange γ = pairing f f + pairing g g := by
  let u (i : Fin 2) : Space → ℝ := if i = 0 then f else g
  let ψ (i : Fin 2) (x : Space) : ℂ := Real.sqrt (u i x)
  have hu (i : Fin 2) (x : Space) : 0 ≤ u i x := by
    by_cases hi : i = 0 <;> simp [u, hi, hf x, hg x]
  have hui (i : Fin 2) : Integrable (u i) := by
    by_cases hi : i = 0 <;> simp [u, hi, hfi, hgi]
  have hum (i : Fin 2) : ∫ x, u i x = 1 := by
    by_cases hi : i = 0 <;> simp [u, hi, hfm, hgm]
  have huv (i j : Fin 2) (hij : i ≠ j) (x : Space) : u i x = 0 ∨ u j x = 0 := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change f x = 0 ∨ g x = 0
      exact hdis x
    · change g x = 0 ∨ f x = 0
      exact (hdis x).symm
    · exact (hij rfl).elim
  have hprod (i j : Fin 2) (x : Space) :
      conj (ψ i x) * ψ j x = if i = j then (u i x : ℂ) else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      dsimp only [ψ]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hu i x)]
    · rcases huv i j hij x with h | h <;> simp [ψ, h, hij]
  have hp : Filled ψ := by
    refine ⟨fun _ => ⟨by norm_num,le_rfl⟩, ?_, ?_⟩
    · intro i j
      simp_rw [Complex.star_def, mul_comm (ψ i _) _, hprod]
      by_cases he : j = i
      · simp only [he, ite_true]
        exact (hui i).ofReal
      · simp [he]
    · intro i j
      simp_rw [Complex.star_def, mul_comm (ψ i _) _, hprod]
      by_cases he : j = i
      · simp [he, integral_complex_ofReal, hum]
      · simp [he, Ne.symm he]
  have he (i x) : ‖ψ i x‖^2 = u i x := by
    simp [ψ, Real.sq_sqrt (hu i x)]
  have hd : density ψ = (fun x => f x + g x) := by
    funext x
    simp [density, he, u]
  have hl (i) : MemLp (ψ i) 2 volume := by
    have hm : AEStronglyMeasurable (ψ i) volume :=
      (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable
        (hui i).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm hm).mpr (orbital_int hp i)
  refine ⟨ψ,hp,hl,hd,?_⟩
  have hD := energy_finite (density ψ) (density_nonneg ψ) (pair_int hp) (by rwa [hd])
  have ha : FiniteEnergy f := signed_energy_of_bound hD hfi (fun x => by
    rw [hd,abs_of_nonneg (hf x)]; exact le_add_of_nonneg_right (hg x))
  have hb : FiniteEnergy g := signed_energy_of_bound hD hgi (fun x => by
    rw [hd,abs_of_nonneg (hg x)]; exact le_add_of_nonneg_left (hf x))
  rw [fock_pairing hp hD]
  unfold pairing
  unfold FiniteEnergy at ha hb
  rw [← integral_add ha hb]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  rcases p with ⟨x,y⟩
  have h0 (x) : ψ 0 x = 0 ∨ ψ 1 x = 0 := by
    rcases hdis x with h|h
    · left; simp [ψ,u,h]
    · right; simp [ψ,u,h]
  have eq (z) : ‖ψ 0 z‖^2 = f z := he 0 z
  have eq' (z) : ‖ψ 1 z‖^2 = g z := he 1 z
  simp only [hole, FormalChem.QuantumChemistry.CoordinateScaling.exchangeKernel,
    Fin.sum_univ_two, ← eq x, ← eq y, ← eq' x, ← eq' y]
  rcases h0 x with h|h <;> simp [h,mul_pow]

theorem compact_ratio {f : Space → ℝ} (hu : UnitDensity f) {R : ℝ} (hR : 0 < R)
    (hsupport : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) : pairing f f / moment f ∈ twoRatios := by
  obtain ⟨hf,hfi,hm,hI⟩ := hu
  let t : Space := EuclideanSpace.single 0 (4*R)
  let g (x : Space) := f (x-t)
  have ht : ‖t‖ = 4*R := by
    dsimp [t]
    rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hgi : Integrable g := hfi.comp_sub_right t
  have hgm : ∫ x, g x = 1 := (integral_sub_right_eq_self (μ := (volume : Measure Space)) f t).trans hm
  have hgn (x : Space) : 0 ≤ g x := hf (x-t)
  have hgap (x y : Space) (hx : f x ≠ 0) (hy : g y ≠ 0) : 2*R ≤ ‖x-y‖ := by
    have h₁ := norm_add_le x (t-x)
    rw [show x + (t-x) = t by abel] at h₁
    have h₂ := norm_add_le (y-x) (t-y)
    rw [show y-x+(t-y) = t-x by abel, norm_sub_rev y x, norm_sub_rev t y] at h₂
    linarith only [ht, h₁, h₂, hsupport x hx, hsupport (y-t) hy]
  have hdis (x : Space) : f x = 0 ∨ g x = 0 := by
    by_cases hx : f x = 0
    · exact Or.inl hx
    · right
      by_contra hy
      have hh := hgap x x hx hy
      simp only [sub_self, norm_zero] at hh
      linarith
  have hKsub (z : Pairs) : interaction (z.1-t) (z.2-t) = interaction z.1 z.2 := by
    rw [interaction, interaction, show z.1-t-(z.2-t) = z.1-z.2 by abel]
  let F (z : Pairs) := interaction z.1 z.2 * (f z.1 * f z.2)
  have hFtrans (z : Pairs) : F (z - (t,t)) = interaction z.1 z.2 * (g z.1 * g z.2) := by
    change interaction (z.1-t) (z.2-t) * (g z.1 * g z.2) = _
    rw [hKsub]
  let _ : (volume : Measure Pairs).IsAddRightInvariant := by
    change ((volume : Measure Space).prod volume).IsAddRightInvariant
    infer_instance
  have hgg : pairing g g = pairing f f := by
    change (∫ z : Pairs, interaction z.1 z.2 * (g z.1 * g z.2)) = ∫ z, F z
    simpa only [hFtrans] using
      integral_sub_right_eq_self (μ := (volume : Measure Pairs)) F (t, t)
  have hgmoment : (∫ x, g x ^ (4/3 : ℝ)) = ∫ x, f x ^ (4/3 : ℝ) :=
    integral_sub_right_eq_self (μ := (volume : Measure Space)) (fun x => f x ^ (4/3 : ℝ)) t
  have hI' : Integrable (fun x => (f x + g x) ^ (4/3 : ℝ)) := by
    refine (hI.add (hI.comp_sub_right t)).congr (.of_forall fun x => ?_)
    rcases hdis x with h | h
    · change f x ^ (4/3 : ℝ) + g x ^ (4/3 : ℝ) = _
      simp [h, Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)]
    · change f x ^ (4/3 : ℝ) + g x ^ (4/3 : ℝ) = _
      simp [h, Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)]
  obtain ⟨γ,ho,hl,hρ,he⟩ := disjoint_pair f g hf hgn hdis hfi hgi hm hgm hI'
  have hgI : Integrable fun x => g x^(4/3:ℝ) := hI.comp_sub_right t
  have e (x) : (f x + g x)^(4/3:ℝ) = f x^(4/3:ℝ) + g x^(4/3:ℝ) := by
    rcases hdis x with h|h <;> simp [h,Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
  refine ⟨γ,⟨ho,hl,by rwa [hρ]⟩,?_⟩
  change -fockExchange γ / moment (density γ) = pairing f f / moment f
  rw [he,hgg,hρ]
  unfold moment
  simp_rw [e]
  rw [integral_add hI hgI,hgmoment,← two_mul,← two_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

end
end FormalChemResearch.PerdewSunFx.Sharp
