import Conjectures.RefinedBMV.Phase7AsymptoticAndD3M5.Compositions

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase7
open Finset Filter Topology
noncomputable section
variable {k m : ℕ}

open Asymptotics

private theorem geometric_step {x : Fin (m+1) → ℝ} {i : Fin (m+1)} (hi : 0 ≤ x i)
    (hlt : x i < 1) {s : ℝ}
    (hb : ∀ n, 0 ≤ homogeneous (x ∘ i.succAbove) n ∧
      homogeneous (x ∘ i.succAbove) n ≤ countComp k n)
    (hs : Tendsto (fun n => homogeneous (x ∘ i.succAbove) n / countComp k n) atTop (𝓝 s)) :
    Tendsto (fun n => homogeneous x n / countComp k n) atTop (𝓝 ((1 - x i)⁻¹ * s)) := by
  let f (n t : ℕ) := if t ≤ n then
    x i ^ t * (homogeneous (x ∘ i.succAbove) (n-t) / countComp k n) else 0
  have hp (t : ℕ) : Tendsto (fun n => f n t) atTop (𝓝 (x i ^ t * s)) := by
    have h := ((hs.comp (tendsto_sub_atTop_nat t)).mul (count_shift k t)).const_mul (x i ^ t)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop t] with n hn
    simp only [f, ite_eq_left hn, Function.comp_apply]
    field_simp [(count_pos k (n-t)).ne']
  have hb' : ∀ᶠ n in atTop, ∀ t, ‖f n t‖ ≤ x i ^ t := by
    apply Eventually.of_forall
    intro n t
    unfold f
    split
    · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hi _)
        (div_nonneg (hb _).1 (count_pos _ _).le))]
      exact mul_le_of_le_one_right (pow_nonneg hi _)
        ((div_le_one (count_pos _ _)).mpr ((hb _).2.trans (count_mono k (Nat.sub_le _ _))))
    · rw [norm_zero]; exact pow_nonneg hi _
  have hlim := tendsto_tsum_of_dominated_convergence (f := f) (g := fun t => x i ^ t * s)
    (summable_geometric_of_lt_one hi hlt) hp hb'
  rw [tsum_mul_right, tsum_geometric_of_lt_one hi hlt] at hlim
  apply hlim.congr'
  exact Eventually.of_forall fun n => by
    change (∑' t, f n t) = homogeneous x n / countComp k n
    rw [tsum_eq_sum (s := range (n+1)) (fun t ht => ite_eq_right (by simpa using ht)),
      homogeneous_split x i, sum_div]
    refine sum_congr rfl fun t ht => ?_
    simp only [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp ht)), mul_div_assoc]

private theorem homogeneous_limit {x : Fin (k+1) → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => homogeneous x n / countComp k n) atTop
      (𝓝 (if ∀ j, x j = 1 then 1 else 0)) := by
  split
  next h =>
    have he (n : ℕ) : homogeneous x n = countComp k n := by
      simp [homogeneous, h, card_compositions n _ (by omega : 1 ≤ k+1), countComp,
        ← Nat.add_assoc]
    simp only [he, div_self (count_pos _ _).ne']
    exact tendsto_const_nhds
  next h =>
    push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨hb, hs⟩ := homogeneous_short (x := x ∘ i.succAbove) (fun j => hx _)
    simpa only [mul_zero] using geometric_step (i := i) (hx i).1
      ((hx i).2.lt_of_ne hi) hb hs

private theorem target_limit {x : Fin (k+2) → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin (k+2)) (hi : x i < 1) :
    Tendsto (fun n : ℕ => countComp (k+1) n * (∏ j, x j) ^ ((n : ℝ) / (k+2 : ℕ)) /
      scale k n) atTop (𝓝 0) := by
  have hu : 0 ≤ ∏ j, x j := prod_nonneg fun j _ => (hx j).1
  have hv : ∏ j, x j < 1 := by
    rw [Fin.prod_univ_succAbove x i]
    exact (mul_le_of_le_one_right (hx i).1
      (prod_le_one₀ (fun j _ => (hx _).1) (fun j _ => (hx _).2))).trans_lt hi
  let r := (∏ j, x j) ^ (1 / (k+2 : ℕ) : ℝ)
  have hr : r < 1 := Real.rpow_lt_one hu hv (by positivity)
  have hn : 0 ≤ r := Real.rpow_nonneg hu _
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hn hr).div_const
    ((k : ℝ)+1)
  rw [zero_div] at h
  have he := ((count_equiv (k+1)).mul
    (IsEquivalent.refl (u := fun n => r ^ n))).div (IsEquivalent.refl (u := scale k))
  have ht : Tendsto (fun n => scale (k+1) n * r ^ n / scale k n) atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    simp only [scale, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ]
    field_simp
  apply (he.symm.tendsto_nhds ht).congr'
  exact Eventually.of_forall fun n => by
    simp only [Pi.div_apply, Pi.mul_apply, r, ← Real.rpow_mul_natCast hu, mul_one, div_eq_inv_mul]

def singleLow (x : Fin m → ℝ) (i : Fin m) : Prop :=
  x i < 1 ∧ ∀ l, l ≠ i → x l = 1

open scoped Classical in
theorem kernel_limit {x : Fin (k+2) → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => countComp (k+1) n * deltaKernel n (k+2) x / scale k n) atTop
      (𝓝 (∑ i, if singleLow x i then (1 - x i)⁻¹ else 0)) := by
  classical
  by_cases hx' : ∀ i, x i = 1
  · have hz (n : ℕ) : deltaKernel n (k+2) x = 0 := by
      rw [show x = (fun _ => 1) from funext hx']
      exact deltaKernel_const _ _ (by omega) _ zero_le_one
    simp [hz, singleLow, hx']
  push Not at hx'
  obtain ⟨i, hi⟩ := hx'
  have hlt := (hx i).2.lt_of_ne hi
  have hlim := geometric_step (i := i) (hx i).1 hlt
    (homogeneous_bounds (k := k) (x := x ∘ i.succAbove) (fun j => hx _))
    (homogeneous_limit (fun j => hx (i.succAbove j)))
  have hall : (∀ j, (x ∘ i.succAbove) j = 1) ↔ ∀ l, l ≠ i → x l = 1 := by
    refine ⟨fun h l hl => ?_, fun h j => h _ (i.succAbove_ne j)⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hl
    exact h j
  have he : (∑ j, if singleLow x j then (1 - x j)⁻¹ else 0) =
      (1 - x i)⁻¹ * (if ∀ j, (x ∘ i.succAbove) j = 1 then 1 else 0 : ℝ) := by
    rw [sum_eq_single i]
    · simp only [hall]; simp [singleLow, hlt]
    · intro j _ hj; exact ite_eq_right (fun h => hi (h.2 i hj.symm))
    · simp
  rw [he]
  have hh := ((IsEquivalent.refl (u := homogeneous x)).div (count_equiv k)).tendsto_nhds hlim
  have h := hh.sub (target_limit hx i hlt)
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    have hc : ((compositions n (k+2)).card : ℝ) = countComp (k+1) n := by
      rw [card_compositions _ _ (by omega)]
      simp [countComp, ← Nat.add_assoc]
    dsimp only [Pi.div_apply]
    rw [deltaKernel, kappaKernel, hc, mul_sub, ← mul_assoc, mul_inv_cancel₀ (count_pos _ _).ne',
      one_mul, sub_div]
    rfl

end
end RefinedBMV.Phase7
