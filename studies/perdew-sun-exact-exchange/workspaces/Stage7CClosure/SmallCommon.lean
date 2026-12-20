import Stage7CClosure.SmallWeights

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6

def tSmall : ℝ := 1 / 2^25

theorem split_sum {ι : Type} [Fintype ι] {n : ℕ}
    (f : Fin n → Option ι → Option ι → ℝ) (h : ∀ b, f b none none = 0) :
    (∑ b, ∑ i, ∑ j, f b i j) =
      (∑ i : ι, ∑ b, f b (some i) none) +
      ∑ b, ∑ i, ∑ j : ι, f b i (some j) := by
  simp only [Fintype.sum_option, h, zero_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun b i => f b (some i) none)]

theorem sum_card {ι : Type} [Fintype ι] {f : ι → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) :
    ∑ i, f i ≤ (Fintype.card ι : ℝ) * c := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (g := fun _ => c) (fun i _ => h i)

theorem loc_nonneg (k : ℕ) : 0 ≤ location k := div_nonneg (Nat.cast_nonneg _) unit_pos.le

end Stage7C
