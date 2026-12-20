import PerdewSunSchurPSD.M3NonSphericalN2
import PerdewSunSchurPSD.SchurPSDDuality
import Stage8N2Sharp.Balance
import Stage8N2Sharp.Energy

open PerdewSunSchurPSD MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Stage8N2Sharp
set_option maxHeartbeats 700000

theorem moment_pos (f : Space → ℝ) (hn : ∀ x, 0 ≤ f x) (hm : (∫ x, f x) ≠ 0)
    (hi : Integrable fun x => f x^(4/3:ℝ)) : 0 < ∫ x, f x^(4/3:ℝ) := by
  have h (x) := Real.rpow_nonneg (hn x) (4/3:ℝ)
  refine (integral_nonneg h).lt_of_ne fun he => hm ?_
  have e := (integral_eq_zero_iff_of_nonneg_ae (.of_forall h) hi).mp he.symm
  rw [← integral_zero Space ℝ]
  apply integral_congr_ae
  filter_upwards [e] with x hx
  exact (hn x).eq_or_lt.resolve_right (fun hp => (Real.rpow_pos_of_pos hp _).ne' hx) |>.symm

private theorem rotated (ρ : Space → ℝ) (g d : Space → Triple)
    (hn : ∀ x, 0 ≤ ρ x) (_hi : Integrable ρ) (hD : HasCoulombEnergy ρ)
    (hg : ∀ x, ∑ i, g x i^2 = ρ x^2) (hd : ∀ x, ∑ i, d x i^2 = ρ x^2)
    (hgi : ∀ i, Integrable fun x => g x i) (hdi : ∀ i, Integrable fun x => d x i)
    (dot : ∀ x y, g x ⬝ᵥ g y = d x ⬝ᵥ d y) :
    ∑ i, coulombPair (fun x => g x i) (fun x => g x i) =
    ∑ i, coulombPair (fun x => d x i) (fun x => d x i) := by
  have h1 (i) := signed_energy_of_bound hD (hgi i) (fun x => coord_le (hn x) (hg x) i)
  have h2 (i) := signed_energy_of_bound hD (hdi i) (fun x => coord_le (hn x) (hd x) i)
  unfold HasCoulombEnergy at h1 h2
  unfold coulombPair
  rw [← integral_finsetSum _ (fun i _ => h1 i),← integral_finsetSum _ (fun i _ => h2 i)]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [← Finset.mul_sum,← Finset.mul_sum]
  exact congrArg (coulombHalf z.1 z.2 * ·) (dot z.1 z.2)

private theorem six (ρ : Space → ℝ) (g : Fin 3 → Space → ℝ)
    (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ) (hm : ∫ x, ρ x = 2)
    (hI : Integrable fun x => ρ x^(4/3:ℝ))
    (hg : ∀ x, ∑ i, g i x^2 = ρ x^2) (hgi : ∀ i, Integrable (g i))
    (hgm : ∀ i, ∫ x, g i x = 0) (hgs : ∀ i, ∫ x, g i x^2/ρ x = 2/3)
    {C : ℝ} (hc : LaneEmdenBound C) (hc0 : 0 ≤ C) :
    1/2*coulombPair ρ ρ + 1/2*∑ i, coulombPair (g i) (g i) ≤ C*∫ x, ρ x^(4/3:ℝ) := by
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
  have hd := schur_hartree_of_moment _ hn hi hI
  have hgd (i) := signed_energy_of_bound hd (hgi i) (ha i)
  have hr (i) : Integrable (remn ρ (g i)) := (hs i).sub (hi.div_const 3)
  have hrd (i) : HasCoulombEnergy (remn ρ (g i)) := by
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
  have hr0 : 0 ≤ ∑ i, coulombPair (remn ρ (g i)) (remn ρ (g i)) :=
    Finset.sum_nonneg fun i _ => signedCoulomb _ (hr i).aestronglyMeasurable (hrd i)
  let F (i : Fin 3) (x : Space) := plus ρ (g i) x^(4/3:ℝ) + minus ρ (g i) x^(4/3:ℝ)
  have hF (i) : Integrable (F i) := (hp i).1.add (hm' i).1
  have hsum : (∑ i, ∫ x, F i x) ≤ 3*∫ x, ρ x^(4/3:ℝ) := by
    rw [← integral_finsetSum _ (fun i _ => hF i),← integral_const_mul]
    exact integral_mono (integrable_finsetSum _ fun i _ => hF i) (hI.const_mul 3)
      (fun x => scalarS54_scaled _ (fun i => g i x) (hn x) (hg x))
  have hle (i) : coulombPair (plus ρ (g i)) (plus ρ (g i)) +
      coulombPair (minus ρ (g i)) (minus ρ (g i)) ≤ C * ∫ x, F i x := by
    unfold F minus
    change _ ≤ C * ∫ x, plus ρ (g i) x^(4/3:ℝ) + plus ρ (fun y => -g i y) x^(4/3:ℝ)
    rw [integral_add (hp i).1 (hm' i).1,mul_add]
    exact add_le_add ((hp i).2.2 C hc) ((hm' i).2.2 C hc)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hle i
  rw [he,← Finset.mul_sum] at h
  linarith only [h,hr0,mul_le_mul_of_nonneg_left hsum hc0]

private theorem rank2Overlap_integrable (γ : FiniteRankRDM 2) :
    Integrable (rank2Overlap γ) := by
  exact (γ.overlap_integrable 1 0).congr (.of_forall fun x => mul_comm _ _)

private theorem rank2_density (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1) (x : Space) :
    density γ x = orbitalDensity γ 0 x + orbitalDensity γ 1 x := by
  simp [density, hγ, Fin.sum_univ_two, orbitalDensity]

private theorem rank2_numerator_sq (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1)
    (x : Space) : ∑ i, rank2BlochNumerator γ x i ^ 2 = density γ x ^ 2 := by
  have hw : (rank2Overlap γ x).re ^ 2 + (rank2Overlap γ x).im ^ 2 =
      orbitalDensity γ 0 x * orbitalDensity γ 1 x := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    simp [rank2Overlap, orbitalDensity, mul_pow]
  simp [Fin.sum_univ_three, rank2BlochNumerator, rank2_density γ hγ x]
  linear_combination 4 * hw

private theorem rank2_weighted_bloch (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1)
    (x : Space) (i : Fin 3) : density γ x * rank2Bloch γ x i = rank2BlochNumerator γ x i := by
  by_cases hx : density γ x = 0
  · have hs := rank2_numerator_sq γ hγ x
    rw [hx, zero_pow (by decide : 2 ≠ 0)] at hs
    have hi := Finset.single_le_sum (f := fun j => rank2BlochNumerator γ x j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simp [hx, show rank2BlochNumerator γ x i = 0 by nlinarith [hi]]
  · unfold rank2Bloch
    field_simp

private theorem rank2_numerator_integrable (γ : FiniteRankRDM 2) (i : Fin 3) :
    Integrable (fun x => rank2BlochNumerator γ x i) := by
  fin_cases i
  · exact (rank2Overlap_integrable γ).re.const_mul _
  · exact (rank2Overlap_integrable γ).im.const_mul _
  · exact (orbitalDensity_integrable γ 0).sub (orbitalDensity_integrable γ 1)


theorem rank2_exchange_le (γ : FiniteRankRDM 2) (ho : γ.occ = fun _ => 1)
    (hI : Integrable fun x => density γ x^(4/3:ℝ)) {C : ℝ} (hc : LaneEmdenBound C) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x^(4/3:ℝ) := by
  have hn := density_nonneg γ
  have hi := density_integrable γ
  have hd := schur_hartree_of_moment _ hn hi hI
  have hm : (∫ x, density γ x) = 2 := by
    simp_rw [rank2_density γ ho]
    rw [integral_add (orbitalDensity_integrable γ 0) (orbitalDensity_integrable γ 1)]
    norm_num [integral_orbitalDensity]
  have h0 : 0 ≤ C := by
    have h : ∀ x, 0 ≤ orbitalDensity γ 0 x := fun _ => sq_nonneg _
    have hb (x) : |orbitalDensity γ 0 x| ≤ density γ x := by
      rw [abs_of_nonneg (h x),rank2_density γ ho]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hM := dominated_moment hI hn (orbitalDensity_integrable γ 0)
      (fun x => by linarith [hb x,hn x])
    simp_rw [fun x => abs_of_nonneg (h x)] at hM
    have hD := signed_energy_of_bound hd (orbitalDensity_integrable γ 0) hb
    exact nonneg_of_mul_nonneg_left ((signedCoulomb _ (orbitalDensity_integrable γ 0).aestronglyMeasurable hD).trans
      (hc _ h (orbitalDensity_integrable γ 0) (integral_orbitalDensity γ 0) hD hM))
      (moment_pos _ h (by rw [integral_orbitalDensity]; norm_num) hM)
  have hdm (i) : (∫ x, rank2BlochNumerator γ x i) = 0 := by
    simpa only [rank2_weighted_bloch γ ho] using rank2_bloch_zero_mean γ ho i
  obtain ⟨g,dot,hg,hgi,hgm,hgs⟩ := balance _ _ hn hi hm (rank2_numerator_sq γ ho)
    (rank2_numerator_integrable γ) hdm
  rw [rank2_bloch_exchange_identity γ ho hd]
  simp_rw [rank2_weighted_bloch γ ho]
  rw [← rotated _ _ _ hn hi hd hg (rank2_numerator_sq γ ho) hgi (rank2_numerator_integrable γ) dot]
  exact six _ (fun i x => g x i) hn hi hm hI hg hgi hgm hgs hc h0

end Stage8N2Sharp
