import Conjectures.RefinedBMV.Phase7AsymptoticAndD3M5.Foundation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase7
open Finset Filter Topology
noncomputable section
variable {k m : ℕ}

open Asymptotics

/-- Number of weak compositions into k + 1 parts, as a real scalar. -/
def countComp (k n : ℕ) : ℝ := (n + k).choose k

def scale (k n : ℕ) : ℝ := (n : ℝ) ^ k / k.factorial

theorem count_pos (k n : ℕ) : 0 < countComp k n := by
  unfold countComp
  exact_mod_cast Nat.choose_pos (by omega : k ≤ n + k)

theorem count_mono (k : ℕ) : Monotone (countComp k) := by
  intro a b hab
  unfold countComp
  exact_mod_cast Nat.choose_le_choose k (Nat.add_le_add_right hab k)

theorem count_succ (k n : ℕ) :
    countComp (k + 1) n * (k + 1 : ℝ) = (n + k + 1 : ℝ) * countComp k n := by
  unfold countComp
  exact_mod_cast (Nat.add_one_mul_choose_eq (n + k) k).symm

private theorem scale_shift (k t : ℕ) : scale k ~[atTop] (scale k ∘ (· + t)) := by
  have h : (fun n : ℕ => (n : ℝ) ^ k) ~[atTop] (fun n : ℕ => ((n+t : ℕ) : ℝ) ^ k) := by
    apply (isEquivalent_iff_tendsto_one ?_).mpr
    · change Tendsto (fun n : ℕ => (n : ℝ)^k / ((n+t : ℕ) : ℝ)^k) _ _
      simpa only [div_pow, Nat.cast_add, one_pow] using
        (tendsto_natCast_div_add_atTop (t : ℝ)).pow k
    · filter_upwards [eventually_gt_atTop 0] with n hn
      dsimp
      positivity
  exact h.div (IsEquivalent.refl (u := fun _ => (k.factorial : ℝ)))

theorem count_equiv (k : ℕ) : countComp k ~[atTop] scale k := by
  refine ((isEquivalent_choose k).comp_tendsto (tendsto_add_atTop_nat k)).trans ?_
  exact (scale_shift k k).symm

theorem count_shift (k t : ℕ) :
    Tendsto (fun n => countComp k (n - t) / countComp k n) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat t]
  simp only [Nat.add_sub_cancel]
  apply (isEquivalent_iff_tendsto_one (u := countComp k)
    (v := countComp k ∘ (· + t)) (Eventually.of_forall fun _ => (count_pos _ _).ne')).mp
  refine (count_equiv k).trans (IsEquivalent.trans ?_
    ((count_equiv k).comp_tendsto (tendsto_add_atTop_nat t)).symm)
  exact scale_shift k t

/-- Unaveraged complete homogeneous polynomial. -/
def homogeneous (x : Fin m → ℝ) (n : ℕ) : ℝ :=
  ∑ c ∈ compositions n m, ∏ j, x j ^ c j

theorem homogeneous_split (x : Fin (m+1) → ℝ) (i : Fin (m+1)) (n : ℕ) :
    homogeneous x n = ∑ t ∈ range (n+1), x i ^ t * homogeneous (x ∘ i.succAbove) (n-t) := by
  have h (c : Fin (m+1) → ℕ) (hc : c ∈ compositions n (m+1)) : c i ∈ range (n+1) := by
    have hc' := mem_compositions.mp hc
    rw [Fin.sum_univ_succAbove c i] at hc'
    rw [mem_range]; omega
  unfold homogeneous
  rw [← sum_fiberwise_of_maps_to (g := fun c => c i) h]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [mul_sum]
  symm
  apply sum_nbij' (fun c => Fin.insertNth (α := fun _ => ℕ) i t c)
    (fun c => i.removeNth c)
  · intro c hc
    simp only [mem_filter, mem_compositions, Fin.sum_univ_succAbove _ i,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, and_true]
    rw [mem_compositions.mp hc]; omega
  · intro c hc
    rw [mem_filter, mem_compositions, Fin.sum_univ_succAbove _ i] at hc
    rw [mem_compositions]
    change ∑ j, c (i.succAbove j) = n - t
    omega
  · intro c _; exact Fin.removeNth_insertNth _ _ _
  · intro c hc
    rw [Fin.insertNth_removeNth, ← (mem_filter.mp hc).2, Function.update_eq_self]
  · intro c _
    rw [Fin.prod_univ_succAbove _ i]
    simp

theorem homogeneous_bounds {x : Fin (k+1) → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) : 0 ≤ homogeneous x n ∧ homogeneous x n ≤ countComp k n := by
  constructor
  · exact sum_nonneg fun _ _ => prod_nonneg fun i _ => pow_nonneg (hx i).1 _
  calc
    _ ≤ ∑ _c ∈ compositions n (k+1), (1 : ℝ) := by
      exact sum_le_sum fun c _ => prod_le_one₀ (fun j _ => pow_nonneg (hx j).1 _)
        (fun j _ => pow_le_one₀ (hx j).1 (hx j).2)
    _ = _ := by simp [card_compositions n _ (by omega : 1 ≤ k+1), countComp, ← Nat.add_assoc]

theorem homogeneous_short {x : Fin k → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ n, 0 ≤ homogeneous x n ∧ homogeneous x n ≤ countComp k n) ∧
    Tendsto (fun n => homogeneous x n / countComp k n) atTop (𝓝 0) := by
  cases k with
  | zero =>
    have he (n : ℕ) (hn : 0 < n) : homogeneous x n = 0 := by
      have h : compositions n 0 = ∅ := by ext; simp [hn.ne]
      simp [homogeneous, h]
    constructor
    · intro n
      cases n with
      | zero => simp [homogeneous, countComp, show compositions 0 0 = univ by
          ext; simp only [mem_compositions, sum_empty, Finset.univ_eq_empty, mem_univ]]
      | succ n => rw [he _ (by omega)]; exact ⟨le_rfl, (count_pos _ _).le⟩
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp [he n hn]
  | succ k =>
    have hr (n : ℕ) : countComp k n / countComp (k+1) n =
        (k + 1 : ℝ) / (n + k + 1 : ℝ) := by
      rw [div_eq_div_iff (count_pos _ _).ne' (by positivity)]
      linarith only [count_succ k n]
    constructor
    · intro n
      refine ⟨(homogeneous_bounds hx n).1, (homogeneous_bounds hx n).2.trans ?_⟩
      rw [← div_le_one (count_pos (k+1) n), hr, div_le_one (by positivity)]
      simp
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun n => countComp k n / countComp (k+1) n) ?_
        (fun n => div_nonneg (homogeneous_bounds hx n).1 (count_pos _ _).le)
        (fun n => div_le_div_of_nonneg_right (homogeneous_bounds hx n).2 (count_pos _ _).le)
      simp_rw [hr]
      apply tendsto_const_nhds.div_atTop
      apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
      intro n; linarith [Nat.cast_nonneg (α := ℝ) k]

end
end RefinedBMV.Phase7
