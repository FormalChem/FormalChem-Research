module

public import FormalChemResearch.RefinedBMV.AsymptoticKernel

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open PowerSeries Finset Filter
open scoped Topology
noncomputable section
variable {M : ℝ} {k : ℕ}

def leadingKernel {m : ℕ} (x : Fin m → ℝ) (M : ℝ) : ℝ :=
  ∑ i, if x i < M then topFactor x M (univ.erase i) * (1 - x i/M)⁻¹ else 0

private theorem single_low {m : ℕ} {x : Fin m → ℝ} (i : Fin m) (hi : x i < M) :
    leadingKernel x M = topFactor x M (univ.erase i) * (1 - x i/M)⁻¹ := by
  unfold leadingKernel
  rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left hi]
  intro j _ hj
  have h : ¬ ∀ t ∈ univ.erase j, x t = M :=
    fun e => hi.ne (e i (mem_erase.mpr ⟨hj.symm,mem_univ _⟩))
  rw [topFactor,ite_eq_right h,zero_mul,ite_self]

private theorem scaled_exponential {a : ℝ} (hm : 0 < M) (ha : 0 ≤ a) (hlt : a < M) (k : ℕ) :
    Tendsto (fun n : ℕ => ((n+(k+1)).choose (k+1):ℝ)*a^n / growth M k n)
      atTop (𝓝 0) := by
  have hp := div_nonneg ha hm.le
  have he := (div_lt_one hm).mpr hlt
  have h := (choose_ratio (k+1)).mul
    ((tendsto_self_mul_const_pow_of_lt_one hp he).add (tendsto_pow_atTop_nhds_zero_of_lt_one hp he))
  rw [add_zero,mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [growth,pow_succ,div_pow]
  field_simp

theorem kernel_asymptotic (hm : 0 < M) (x : Fin (k+2) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc 0 M) :
    Tendsto (fun n => ((n+(k+1)).choose (k+1):ℝ)*defectKernel (m := k+1) x n /
      growth M k n) atTop (𝓝 (leadingKernel x M / k.factorial)) := by
  by_cases h : ∀ i, x i = M
  · have he : x = fun _ => M := funext h
    rw [he]
    simp [kernel_constant hm.le,leadingKernel]
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hl := (hx i).2.lt_of_ne hi
  let a := (∏ j, x j)^((1:ℝ)/(k+2:ℕ))
  have hu : 0 ≤ ∏ j, x j := prod_nonneg fun j _ => (hx j).1
  have ha : 0 ≤ a := Real.rpow_nonneg hu _
  have he : a^(k+2) = ∏ j, x j := by
    unfold a
    rw [← Real.rpow_mul_natCast hu,div_mul_cancel₀ _ (by positivity),Real.rpow_one]
  have hlt : a < M := by
    by_contra! e
    have hp := pow_le_pow_left₀ hm.le e (k+2)
    rw [he,← mul_prod_erase univ x (mem_univ i)] at hp
    have u : ∏ j ∈ univ.erase i, x j ≤ M^(k+1) := by
      simpa [card_erase_of_mem] using Finset.prod_le_prod₀ (s := univ.erase i)
        (f := x) (g := fun _ => M) (fun j _ => (hx j).1) (fun j _ => (hx j).2)
    have t := (mul_le_mul_of_nonneg_left u (hx i).1).trans_lt
      (mul_lt_mul_of_pos_right hl (pow_pos hm (k+1)))
    rw [← pow_succ'] at t
    exact t.not_ge hp
  have ht := top_limit hm x hx (univ.erase i) k (by simp [card_erase_of_mem])
  have v := (geometric_transfer hm (hx i).1 hl ht).sub (scaled_exponential hm ha hlt k)
  rw [sub_zero,div_mul_eq_mul_div] at v
  rw [single_low i hl]
  refine v.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  have hc : (0:ℝ) < (n+(k+1)).choose (k+1) := by
    exact_mod_cast Nat.choose_pos (by omega : k+1 ≤ n+(k+1))
  rw [mul_prod_erase univ (fun j => geom (x j)) (mem_univ i),defectKernel,
    mul_sub,mul_div_cancel₀ _ hc.ne',sub_div]
  unfold a
  rw [← Real.rpow_mul_natCast hu,one_div,inv_mul_eq_div]

end
end FormalChemResearch.RefinedBMV
