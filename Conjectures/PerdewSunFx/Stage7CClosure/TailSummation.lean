import Stage7CClosure.TailWeights
import Stage7CClosure.TailEval

noncomputable section
namespace Stage7C.Dyad
open PerdewSunSchurPSD6

theorem weighted_split {ι : Type} [Fintype ι] {n : ℕ}
    (W : Fin n → Option ι → Option ι → ℝ) (F : Option ι → Option ι → ℝ)
    (h : F none none = 0) :
    (∑ b, ∑ i, ∑ j, W b i j * F i j) =
      (∑ i, (∑ b, W b (some i) none) * F (some i) none) +
      (∑ j, (∑ b, W b none (some j)) * F none (some j)) +
      ∑ i, ∑ j, (∑ b, W b (some i) (some j)) * F (some i) (some j) := by
  have he : (∑ b, ∑ i, ∑ j, W b i j * F i j) =
      ∑ i, ∑ j, (∑ b, W b i j) * F i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [he]
  simp only [Fintype.sum_option, h, mul_zero, zero_add, Finset.sum_add_distrib]
  ac_rfl

theorem herm_up (F : Option EI → Option EI → ℝ)
    (L R : Fin 8 → ℝ) (M : Fin 8 → Fin 8 → ℝ)
    {l r : ℕ → ℕ} {m : ℕ → ℕ → ℕ}
    (hz : F none none = 0)
    (hl : ∀ i k, F (some (i,k)) none = s6PolyBound k.val * L i)
    (hr : ∀ j k, F none (some (j,k)) = s6PolyBound k.val * R j)
    (hm : ∀ i j k q, F (some (i,k)) (some (j,q)) = s6PolyBound (k.val+q.val) * M i j)
    (hl' : ∀ i, Up (L i) (l i.val)) (hr' : ∀ j, Up (R j) (r j.val))
    (hm' : ∀ i j, Up (M i j) (m i.val j.val)) :
    Up (∑ b, ∑ i, ∑ j, cBlockAbsWeight (certificate.E b) i j * F i j) (herm l r m) := by
  rw [weighted_split (fun b => cBlockAbsWeight (certificate.E b)) F hz]
  change Up ((∑ i : EI, E (some i) none * F (some i) none) +
    (∑ j : EI, E none (some j) * F none (some j)) +
    ∑ i : EI, ∑ j : EI, E (some i) (some j) * F (some i) (some j)) _
  simp only [Fintype.sum_prod_type, hl, hr, hm, ← mul_assoc]
  unfold herm
  refine Up.add (Up.add (Up.sum fun i => ?_) (Up.sum fun j => ?_)) (Up.sum fun i => ?_)
  · simpa only [colW, Finset.sum_mul] using (col_up i).mul (hl' i)
  · simp only [e_symm none]
    simpa only [colW, Finset.sum_mul] using (col_up j).mul (hr' j)
  · rw [Finset.sum_comm]
    apply Up.sum
    intro j
    simpa only [matW, Finset.sum_mul] using (mat_up i j).mul (hm' i j)

theorem yuk_up (F : Option (Fin 14) → Option (Fin 14) → ℝ)
    {l r : ℕ → ℕ} {m : ℕ → ℕ → ℕ} (hz : F none none = 0)
    (hl : ∀ i, Up (F (some i) none) (l i.val)) (hr : ∀ j, Up (F none (some j)) (r j.val))
    (hm : ∀ i j, Up (F (some i) (some j)) (m i.val j.val)) :
    Up (∑ b, ∑ i, ∑ j, cBlockAbsWeight (certificate.Y b) i j * F i j) (yuk l r m) := by
  rw [weighted_split (fun b => cBlockAbsWeight (certificate.Y b)) F hz]
  unfold yuk
  exact Up.add (Up.add (Up.sum fun i => (y_weight_up (some i) none).mul (hl i))
    (Up.sum fun j => (y_weight_up none (some j)).mul (hr j)))
    (Up.sum fun i => Up.sum fun j => (y_weight_up (some i) (some j)).mul (hm i j))

end Stage7C.Dyad
