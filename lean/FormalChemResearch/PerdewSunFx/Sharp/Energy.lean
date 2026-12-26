module

public import FormalChemResearch.PerdewSunFx.Sharp.Cost
public import FormalChemResearch.PerdewSunFx.Sharp.Trials

public section

namespace FormalChemResearch.PerdewSunFx.Sharp

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory Filter Set
open scoped Topology

noncomputable section
set_option maxHeartbeats 900000

theorem signed_energy_of_bound {ρ f : Space → ℝ} (hD : FiniteEnergy ρ)
    (hf : Integrable f) (h : ∀ x, |f x| ≤ ρ x) : FiniteEnergy f := by
  have hc (x y : Space) : 0 ≤ interaction x y := by unfold interaction; positivity
  have hm := hf.aestronglyMeasurable
  unfold FiniteEnergy at *
  refine hD.mono' (((measurable_const.div (measurable_const.mul
    (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable :
      AEStronglyMeasurable (fun z : Pairs => interaction z.1 z.2) volume).mul
        (hm.comp_fst.mul hm.comp_snd)) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hc _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (h _) (h _) (abs_nonneg _) ((abs_nonneg _).trans (h _))) (hc _ _)

@[expose] def plus (ρ a : Space → ℝ) : Space → ℝ :=
  fun x => trial (ρ x) (a x)

@[expose] def minus (ρ a : Space → ℝ) : Space → ℝ := plus ρ (-a)

@[expose] def remn (ρ a : Space → ℝ) : Space → ℝ :=
  fun x => fluct (ρ x) (a x)

theorem trial_data {ρ a : Space → ℝ} (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ)
    (hm : ∫ x, ρ x = 2) (hI : Integrable fun x => ρ x^(4/3:ℝ))
    (ha : ∀ x, |a x| ≤ ρ x) (hai : Integrable a) (ham : ∫ x, a x = 0)
    (hs : Integrable fun x => a x^2/ρ x) (hsm : ∫ x, a x^2/ρ x = 2/3) :
    Integrable (fun x => plus ρ a x ^ (4/3:ℝ)) ∧ FiniteEnergy (plus ρ a) ∧
    ∀ C, UnitBound C → pairing (plus ρ a) (plus ρ a) ≤ C * ∫ x, plus ρ a x^(4/3:ℝ) := by
  have hp (x) : 0 ≤ plus ρ a x := trial_nonneg (hn x) _
  have hl (x) : |plus ρ a x| ≤ 3*ρ x := by rw [abs_of_nonneg (hp _)]; exact trial_le (ha x)
  have hpi : Integrable (plus ρ a) := by
    have hme : AEMeasurable (plus ρ a) volume := by
      unfold plus trial
      have := hi.aemeasurable
      have := hai.aemeasurable
      fun_prop
    exact (hi.const_mul 3).mono' hme.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hl x)
  have hpm := dominated_moment hI hn hpi hl
  simp_rw [fun x => abs_of_nonneg (hp x)] at hpm
  have hD := energy_finite _ hp hpi hpm
  exact ⟨hpm,hD,fun C hc => hc _ hp hpi (trial_mass _ _ ha hi hai hs hm ham hsm) hD hpm⟩

private def kernel (f : Space → ℝ) : Pairs → ℝ :=
  fun z => interaction z.1 z.2 * (f z.1 * f z.2)

theorem hartree_identity (ρ : Space → ℝ) (g : Fin 3 → Space → ℝ)
    (ha : ∀ i x, |g i x| ≤ ρ x) (hz : ∀ x, ∑ i, remn ρ (g i) x = 0)
    (hd : FiniteEnergy ρ) (hg : ∀ i, FiniteEnergy (g i))
    (hh : ∀ i, FiniteEnergy (remn ρ (g i)))
    (hp : ∀ i, FiniteEnergy (plus ρ (g i))) (hm : ∀ i, FiniteEnergy (minus ρ (g i))) :
    ∑ i, (pairing (plus ρ (g i)) (plus ρ (g i)) + pairing (minus ρ (g i)) (minus ρ (g i))) =
    3/2 * pairing ρ ρ + 3/2 * ∑ i, pairing (g i) (g i) +
      9/8 * ∑ i, pairing (remn ρ (g i)) (remn ρ (g i)) := by
  have e (z : Pairs) :
      ∑ i, (kernel (plus ρ (g i)) z + kernel (minus ρ (g i)) z) =
        3/2 * kernel ρ z + 3/2 * (∑ i, kernel (g i) z) +
        9/8 * (∑ i, kernel (remn ρ (g i)) z) :=
    products (a := fun i => g i z.1) (b := fun i => g i z.2) (interaction z.1 z.2)
      (fun i => ha i _) (fun i => ha i _) (hz _) (hz _)
  have hi (i) : Integrable (fun z => kernel (plus ρ (g i)) z + kernel (minus ρ (g i)) z) :=
    (hp i).add (hm i)
  have he := congrArg (fun f : Pairs → ℝ => ∫ z, f z) (funext e)
  unfold kernel at hi
  unfold FiniteEnergy at hd hg hh hp hm
  unfold kernel at he
  rw [integral_finsetSum _ (fun i _ => hi i),
    integral_add (f := fun z : Pairs => 3/2*(interaction z.1 z.2 * (ρ z.1 * ρ z.2)) + 3/2*∑ i, interaction z.1 z.2 * (g i z.1 * g i z.2))
      ((hd.const_mul (3/2)).add ((integrable_finsetSum _ fun i _ => hg i).const_mul (3/2)))
      ((integrable_finsetSum _ fun i _ => hh i).const_mul (9/8))] at he
  rw [integral_add (hd.const_mul (3/2)) ((integrable_finsetSum _ fun i _ => hg i).const_mul (3/2)),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun i _ => hg i),integral_finsetSum _ (fun i _ => hh i)] at he
  simp_rw [fun i => integral_add (hp i) (hm i)] at he
  exact he
theorem moment_pos (f : Space → ℝ) (hn : ∀ x, 0 ≤ f x) (hm : (∫ x, f x) ≠ 0)
    (hi : Integrable fun x => f x^(4/3:ℝ)) : 0 < ∫ x, f x^(4/3:ℝ) := by
  have h (x) := Real.rpow_nonneg (hn x) (4/3:ℝ)
  refine (integral_nonneg h).lt_of_ne fun he => hm ?_
  have e := (integral_eq_zero_iff_of_nonneg_ae (.of_forall h) hi).mp he.symm
  rw [← integral_zero Space ℝ]
  apply integral_congr_ae
  filter_upwards [e] with x hx
  exact (hn x).eq_or_lt.resolve_right (fun hp => (Real.rpow_pos_of_pos hp _).ne' hx) |>.symm

theorem rotated (ρ : Space → ℝ) (g d : Space → (Fin 3 → ℝ))
    (hn : ∀ x, 0 ≤ ρ x) (_hi : Integrable ρ) (hD : FiniteEnergy ρ)
    (hg : ∀ x, ∑ i, g x i^2 = ρ x^2) (hd : ∀ x, ∑ i, d x i^2 = ρ x^2)
    (hgi : ∀ i, Integrable fun x => g x i) (hdi : ∀ i, Integrable fun x => d x i)
    (dot : ∀ x y, g x ⬝ᵥ g y = d x ⬝ᵥ d y) :
    ∑ i, pairing (fun x => g x i) (fun x => g x i) =
    ∑ i, pairing (fun x => d x i) (fun x => d x i) := by
  have h1 (i) := signed_energy_of_bound hD (hgi i) (fun x => coord_le (hn x) (hg x) i)
  have h2 (i) := signed_energy_of_bound hD (hdi i) (fun x => coord_le (hn x) (hd x) i)
  unfold FiniteEnergy at h1 h2
  unfold pairing
  rw [← integral_finsetSum _ (fun i _ => h1 i),← integral_finsetSum _ (fun i _ => h2 i)]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [← Finset.mul_sum,← Finset.mul_sum]
  exact congrArg (interaction z.1 z.2 * ·) (dot z.1 z.2)

theorem six (ρ : Space → ℝ) (g : Fin 3 → Space → ℝ)
    (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ) (hm : ∫ x, ρ x = 2)
    (hI : Integrable fun x => ρ x^(4/3:ℝ))
    (hg : ∀ x, ∑ i, g i x^2 = ρ x^2) (hgi : ∀ i, Integrable (g i))
    (hgm : ∀ i, ∫ x, g i x = 0) (hgs : ∀ i, ∫ x, g i x^2/ρ x = 2/3)
    {C : ℝ} (hc : UnitBound C) (hc0 : 0 ≤ C) :
    1/2*pairing ρ ρ + 1/2*∑ i, pairing (g i) (g i) ≤ C*∫ x, ρ x^(4/3:ℝ) := by
  have ha (i x) := coord_le (v := fun j => g j x) (hn x) (hg x) i
  have hs (i) : Integrable (fun x => g i x^2/ρ x) := by
    simp_rw [sq]
    refine hi.mono' ((((hgi i).aemeasurable.mul (hgi i).aemeasurable).div
      hi.aemeasurable).aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact prod_le (ha i x) (ha i x)
  have hp (i) := trial_data hn hi hm hI (ha i) (hgi i) (hgm i) (hs i) (hgs i)
  have hmi (i) : Integrable (fun x => (-g i x)^2/ρ x) := by simpa only [neg_sq] using hs i
  have hms (i) : (∫ x, (-g i x)^2/ρ x) = 2/3 := by simp only [neg_sq,hgs]
  have hmn (i) : (∫ x, -g i x) = 0 := by rw [integral_neg,hgm,neg_zero]
  have hm' (i) := trial_data (a := fun x => -g i x) hn hi hm hI
    (fun x => by rw [abs_neg]; exact ha i x) (hgi i).neg (hmn i) (hmi i) (hms i)
  have hd := energy_finite _ hn hi hI
  have hgd (i) := signed_energy_of_bound hd (hgi i) (ha i)
  have hr (i) : Integrable (remn ρ (g i)) := (hs i).sub (hi.div_const 3)
  have hrd (i) : FiniteEnergy (remn ρ (g i)) := by
    apply signed_energy_of_bound hd (hr i)
    intro x
    have h := prod_le (ha i x) (ha i x)
    rw [← sq] at h
    unfold remn fluct
    exact abs_le.mpr ⟨by linarith [div_nonneg (sq_nonneg (g i x)) (hn x),hn x],
      by linarith [(le_abs_self _).trans h,hn x]⟩
  have hz (x) : ∑ i, remn ρ (g i) x = 0 := by
    simp only [remn,fluct,Finset.sum_sub_distrib,squareSum (v := fun i => g i x) (hg x),
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have he := hartree_identity ρ g ha hz hd hgd hrd (fun i => (hp i).2.1) (fun i => (hm' i).2.1)
  have hr0 : 0 ≤ ∑ i, pairing (remn ρ (g i)) (remn ρ (g i)) :=
    Finset.sum_nonneg fun i _ => signedCoulomb _ (hr i).aestronglyMeasurable (hrd i)
  let F (i : Fin 3) (x : Space) := plus ρ (g i) x^(4/3:ℝ) + minus ρ (g i) x^(4/3:ℝ)
  have hF (i) : Integrable (F i) := (hp i).1.add (hm' i).1
  have hsum : (∑ i, ∫ x, F i x) ≤ 3*∫ x, ρ x^(4/3:ℝ) := by
    rw [← integral_finsetSum _ (fun i _ => hF i),← integral_const_mul]
    exact integral_mono (integrable_finsetSum _ fun i _ => hF i) (hI.const_mul 3)
      (fun x => scalarS54_scaled _ (fun i => g i x) (hn x) (hg x))
  have hle (i) : pairing (plus ρ (g i)) (plus ρ (g i)) +
      pairing (minus ρ (g i)) (minus ρ (g i)) ≤ C * ∫ x, F i x := by
    unfold F minus
    change _ ≤ C * ∫ x, plus ρ (g i) x^(4/3:ℝ) + plus ρ (fun y => -g i y) x^(4/3:ℝ)
    rw [integral_add (hp i).1 (hm' i).1,mul_add]
    exact add_le_add ((hp i).2.2 C hc) ((hm' i).2.2 C hc)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hle i
  rw [he,← Finset.mul_sum] at h
  linarith only [h,hr0,mul_le_mul_of_nonneg_left hsum hc0]

end
end FormalChemResearch.PerdewSunFx.Sharp
