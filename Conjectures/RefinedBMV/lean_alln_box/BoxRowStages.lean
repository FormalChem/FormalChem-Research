import BoxStageData
import BoxRowSound

namespace RefinedBMV.AllNCubic.Interior

theorem box_square_row_mod (m : ℤ) (a : Array ℤ) (k : ℕ) :
    boxSquareRow m a k ≡ boxIntCauchy (fun i => a[i]?.getD 0) (fun i => a[i]?.getD 0) k [ZMOD m] :=
  box_mod_sum_sound .. 

private theorem map_sum_mod {m : ℤ} (t : List ℕ) {f g : ℕ → ℤ}
    (h : ∀ i ∈ t, f i ≡ g i [ZMOD m]) : (t.map f).sum ≡ (t.map g).sum [ZMOD m] := by
  induction t with
  | nil => rfl
  | cons a t ih => exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem box_staged_rows_mod (m : ℤ) (a sq h : Array ℤ) (k : ℕ)
    (hs : ∀ i ≤ k, sq[i]?.getD 0 ≡ boxSquareRow m a i [ZMOD m]) :
    boxSecondRow m sq h k ≡ boxRowTriple m a h k [ZMOD m] := by
  apply (box_mod_sum_sound ..).trans
  apply Int.ModEq.trans _ (box_row_triple_sound m a h (fun i => a[i]?.getD 0)
    (fun i => h[i]?.getD 0) k (fun _ _ => Int.ModEq.refl _) (fun _ _ => Int.ModEq.refl _)).symm
  apply map_sum_mod
  intro i hi
  exact ((hs i (by simpa using List.mem_range.mp hi)).trans (box_square_row_mod m a i)).mul (Int.ModEq.refl _)

end RefinedBMV.AllNCubic.Interior
