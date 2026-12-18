import BoxSecondPieces
import BoxRowSound
import Mathlib.Algebra.BigOperators.Intervals

namespace RefinedBMV.AllNCubic.Interior
open Finset

private theorem second_sum (sq h : Array ℤ) (k start size : ℕ) :
    boxSecondSlice sq h k start size =
      ∑ j ∈ range size, (sq[start+j]?.getD 0)*(h[k-(start+j)]?.getD 0) := by
  have H (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ i ∈ range n,f i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,ih,sum_range_succ]
  rw [boxSecondSlice,H]
  apply sum_congr rfl
  intro i _
  by_cases hz : h[k-(start+i)]?.getD 0=0 <;> simp [hz]

theorem box_second_part_join (m : ℤ) (sq h : Array ℤ) (k start size : ℕ) (v z : ℤ)
    (hp : boxSecondSlice sq h k 0 start ≡ v [ZMOD m])
    (hc : (v+boxSecondSlice sq h k start size)%m=z%m) :
    boxSecondSlice sq h k 0 (start+size) ≡ z [ZMOD m] := by
  rw [second_sum] at hp ⊢
  simp only [Nat.zero_add,sum_range_add] at hp ⊢
  rw [←second_sum]
  exact (hp.add_right _).trans hc

theorem box_second_part_finish (m : ℤ) (sq h : Array ℤ) (k : ℕ) (z : ℤ)
    (hc : boxSecondSlice sq h k 0 (k+1) ≡ z [ZMOD m]) :
    boxSecondRow m sq h k=z%m := by
  let f : ℕ → ℤ := fun i => sq[i]?.getD 0*h[k-i]?.getD 0
  have same : ((List.range (k+1)).map f).sum=boxSecondSlice sq h k 0 (k+1) := by
    unfold boxSecondSlice
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    dsimp only [f,Nat.zero_add]
    split <;> simp_all
  have stable (t : List ℕ) (v : ℤ) (hv : v%m=v) :
      t.foldl (fun a i => (a+f i)%m) v %m = t.foldl (fun a i => (a+f i)%m) v := by
    induction t generalizing v with
    | nil => exact hv
    | cons i t ih => exact ih _ (Int.emod_emod ..)
  rw [←same] at hc
  have hz := (box_mod_sum_sound m (k+1) f).trans hc
  exact (stable (List.range (k+1)) 0 (Int.zero_emod m)).symm.trans hz

end RefinedBMV.AllNCubic.Interior
