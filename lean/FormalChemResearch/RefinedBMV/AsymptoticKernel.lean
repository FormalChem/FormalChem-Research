module

public import FormalChemResearch.RefinedBMV.Kernel

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open PowerSeries Finset Filter
open scoped Topology
noncomputable section

def growth (M : ℝ) (k n : ℕ) := ((n:ℝ)+1)^k * M^n

theorem growth_pos {M : ℝ} (hm : 0 < M) (k n : ℕ) : 0 < growth M k n := by
  unfold growth
  positivity

private theorem shifted_ratio (j : ℕ) :
    Tendsto (fun n : ℕ => (((n-j:ℕ):ℝ)+1)/((n:ℝ)+1)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (j:ℝ))).div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [Nat.cast_sub hn]
  field_simp
  ring

theorem geometric_transfer {M a L : ℝ} (hm : 0 < M) (ha : 0 ≤ a) (hlt : a < M)
    {F : PowerSeries ℝ} {k : ℕ}
    (hf : Tendsto (fun n => coeff n F / growth M k n) atTop (𝓝 L)) :
    Tendsto (fun n => coeff n (geom a * F) / growth M k n) atTop (𝓝 (L * (1-a/M)⁻¹)) := by
  let r := a/M
  have hr : 0 ≤ r := div_nonneg ha hm.le
  have hr' : r < 1 := (div_lt_one hm).mpr hlt
  let f := fun n => coeff n F / growth M k n
  let term := fun n j : ℕ => if j ≤ n then
    f (n-j) * ((((n-j:ℕ):ℝ)+1)/((n:ℝ)+1))^k * r^j else 0
  obtain ⟨C,hC⟩ := hf.norm.bddAbove_range
  have hc (n : ℕ) : ‖f n‖ ≤ C := hC (Set.mem_range_self n)
  have hc' := (norm_nonneg _).trans (hc 0)
  have lim (j : ℕ) : Tendsto (fun n => term n j) atTop (𝓝 (L*r^j)) := by
    have h := ((hf.comp (tendsto_sub_atTop_nat j)).mul ((shifted_ratio j).pow k)).mul_const (r^j)
    rw [one_pow,mul_one] at h
    exact h.congr' ((eventually_ge_atTop j).mono fun n hn => (ite_eq_left hn).symm)
  have bound : ∀ᶠ n in atTop, ∀ j, ‖term n j‖ ≤ C*r^j := by
    filter_upwards with n j
    unfold term
    split
    · have e : (((n-j:ℕ):ℝ)+1)/((n:ℝ)+1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by gcongr; omega)
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg hr _),Real.norm_of_nonneg (show 0 ≤ ((((n-j:ℕ):ℝ)+1)/((n:ℝ)+1))^k by positivity)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul (hc _) (pow_le_one₀ (by positivity) e) (by positivity) hc').trans_eq
          (mul_one _)) (by positivity)
    · rw [norm_zero]; positivity
  have h := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one hr hr').mul_left C) lim bound
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr hr'] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change ∑' j, term n j = coeff n (geom a * F) / growth M k n
  rw [tsum_eq_sum (s := range (n+1)) (by
    intro j hj
    simp only [mem_range] at hj
    exact ite_eq_right (by omega)), coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by simpa using mem_range.mp hj
  unfold term
  rw [ite_eq_left hj',geom,coeff_mk]
  unfold f growth r
  rw [div_pow,div_pow,show M^n = M^(n-j)*M^j by rw [← pow_add,Nat.sub_add_cancel hj']]
  field_simp

theorem choose_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => ((n+k).choose k : ℝ) / ((n:ℝ)+1)^k) atTop (𝓝 (k.factorial:ℝ)⁻¹) := by
  have h (j : ℕ) :
      Tendsto (fun n : ℕ => ((n+1).ascFactorial j:ℝ) / ((n:ℝ)+1)^j) atTop (𝓝 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have a := (tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := (j:ℝ))).div_atTop
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
      have b := a.mul ih
      rw [add_zero,one_mul] at b
      refine b.congr' (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one,pow_succ]
      field_simp
  have g := (h k).div_const (k.factorial:ℝ)
  rw [one_div] at g
  refine g.congr' (Eventually.of_forall fun n => ?_)
  have hk : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp

variable {ι : Type} [DecidableEq ι] {M : ℝ}

def topFactor (x : ι → ℝ) (M : ℝ) (s : Finset ι) : ℝ :=
  if ∀ i ∈ s, x i = M then 1 else 0

theorem top_limit (hm : 0 < M) (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 M)
    (s : Finset ι) (k : ℕ) (hs : s.card = k+1) :
    Tendsto (fun n => coeff n (∏ i ∈ s, geom (x i)) / growth M k n)
      atTop (𝓝 (topFactor x M s / k.factorial)) := by
  induction k generalizing s with
  | zero =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp hs
    simp only [prod_singleton,geom,coeff_mk,growth,pow_zero,one_mul,← div_pow,
      Nat.factorial_zero,Nat.cast_one,div_one,topFactor,mem_singleton,forall_eq]
    by_cases e : x i = M
    · simp [e,hm.ne']
    · rw [ite_eq_right e]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hx i).1 hm.le)
        ((div_lt_one hm).mpr ((hx i).2.lt_of_ne e))
  | succ k ih =>
    by_cases e : ∀ i ∈ s, x i = M
    · rw [topFactor,ite_eq_left e,one_div]
      refine (choose_ratio (k+1)).congr' (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [prod_congr rfl (fun i hi => congrArg geom (e i hi)),prod_const,hs,geom_pow,growth]
      field_simp
    · rw [topFactor,ite_eq_right e,zero_div]
      push Not at e
      obtain ⟨i,hi,he⟩ := e
      rw [← mul_prod_erase s _ hi]
      have u := geometric_transfer hm (hx i).1 ((hx i).2.lt_of_ne he)
        (ih (s.erase i) (by rw [card_erase_of_mem hi,hs]; omega))
      have v := u.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      refine v.congr' (Eventually.of_forall fun n => ?_)
      simp only [growth,pow_succ]
      field_simp

end
end FormalChemResearch.RefinedBMV
