import CompositionMoments

namespace RefinedBMV.Phase5R5
open Phase5R3 Phase5R3.Mirror Finset
noncomputable section
variable {m : ℕ}

def homog (n : ℕ) (u : Fin m → ℝ) :=
  ∑ c ∈ compositions n m, ∏ j, u j ^ c j

theorem homog_const (n : ℕ) (a : ℝ) (hm : 1 ≤ m) :
    homog n (fun _ : Fin m => a) = Nat.choose (n+m-1) (m-1) * a ^ n := by
  unfold homog
  rw [sum_congr rfl (g := fun _ => a ^ n) (by
    intro c hc
    rw [Finset.prod_pow_eq_pow_sum, mem_compositions.mp hc])]
  simp [card_compositions n m hm]

theorem homog_split (n : ℕ) (u : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    homog (n+1) u = homog (n+1) (u ∘ i.succAbove) + u i * homog n u := by
  let ins (k : ℕ) (v : Fin m → ℕ) := i.insertNth (α := fun _ => ℕ) k v
  let tail (v : Fin (m+1) → ℕ) := v ∘ i.succAbove
  have eqv (v : Fin (m+1) → ℕ) : ins (v i) (tail v) = v :=
    i.insertNth_self_removeNth v
  have sm (k : ℕ) (v : Fin m → ℕ) : (∑ j, ins k v j) = k + ∑ j, v j := by
    rw [Fin.sum_univ_succAbove _ i]; simp [ins]
  have pr (k : ℕ) (v : Fin m → ℕ) :
      (∏ j, u j ^ ins k v j) = u i ^ k * ∏ j, u (i.succAbove j) ^ v j := by
    rw [Fin.prod_univ_succAbove _ i]; simp [ins]
  unfold homog
  rw [← sum_filter_add_sum_filter_not (compositions (n+1) (m+1)) (fun c => c i = 0),
    Finset.mul_sum]
  congr 1
  · symm
    apply sum_nbij' (ins 0) tail
    · intro c hc
      simp only [mem_filter, mem_compositions, sm, zero_add, mem_compositions.mp hc, true_and]
      simp [ins]
    · intro c hc
      obtain ⟨he, hz⟩ := mem_filter.mp hc
      have hh := mem_compositions.mp he
      rw [Fin.sum_univ_succAbove _ i, hz, zero_add] at hh
      exact mem_compositions.mpr hh
    · intro c _; funext j; simp [tail, ins]
    · intro c hc; rw [← (mem_filter.mp hc).2]; exact eqv c
    · intro c _; simp [pr]
  · symm
    apply sum_nbij' (fun c => ins (c i + 1) (tail c)) (fun c => ins (c i - 1) (tail c))
    · intro c hc
      have hh := mem_compositions.mp hc
      rw [Fin.sum_univ_succAbove _ i] at hh
      simp only [mem_filter, mem_compositions, sm, tail, Function.comp_def]
      exact ⟨by omega, by simp [ins]⟩
    · intro c hc
      obtain ⟨he, hz⟩ := mem_filter.mp hc
      have hh := mem_compositions.mp he
      rw [Fin.sum_univ_succAbove _ i] at hh
      rw [mem_compositions, sm]
      unfold tail; simp only [Function.comp_apply]; omega
    · intro c _
      simp only [ins, tail, Function.comp_def, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, Nat.add_sub_cancel]
      exact eqv c
    · intro c hc
      have hz := (mem_filter.mp hc).2
      simp only [ins, tail, Function.comp_def, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hz)]
      exact eqv c
    · intro c _
      rw [pr, pow_succ, Fin.prod_univ_succAbove (fun j => u j ^ c j) i]
      simp only [tail, Function.comp_apply]
      ring

theorem homog_diff (n : ℕ) (u : Fin (m+1) → ℝ) (i j : Fin (m+1)) :
    (u j - u i) * homog n u =
      homog (n+1) (u ∘ i.succAbove) - homog (n+1) (u ∘ j.succAbove) := by
  linarith only [homog_split n u i, homog_split n u j]

end
end RefinedBMV.Phase5R5
