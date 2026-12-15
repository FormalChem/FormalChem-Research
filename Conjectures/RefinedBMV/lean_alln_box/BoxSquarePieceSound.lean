import BoxSquarePieces
import BoxRowSound
import Mathlib.Algebra.BigOperators.Intervals

namespace RefinedBMV.AllNCubic.Interior
open Finset

private theorem list_sum (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum=∑ i ∈ range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,sum_range_succ]

private theorem slice_sum (m : ℤ) (a : Array ℤ) (k start size : ℕ) :
    boxSquareSlice m a k start size ≡
      ∑ j ∈ range size, (a[start+j]?.getD 0)*(a[k-(start+j)]?.getD 0) [ZMOD m] := by
  simpa only [boxSquareSlice,list_sum] using box_mod_sum_sound m size (fun j => (a[start+j]?.getD 0)*(a[k-(start+j)]?.getD 0))

private theorem stable (m : ℤ) (n : ℕ) (f : ℕ → ℤ) : boxModSum m n f % m=boxModSum m n f := by
  have H (t : List ℕ) (z : ℤ) (hz : z%m=z) :
      t.foldl (fun acc i => (acc+f i)%m) z % m = t.foldl (fun acc i => (acc+f i)%m) z := by
    induction t generalizing z with
    | nil => exact hz
    | cons i t ih => exact ih _ (Int.emod_emod ..)
  exact H _ _ (Int.zero_emod _)

theorem box_square_part_join (m : ℤ) (a : Array ℤ) (k start size : ℕ) (v z : ℤ)
    (hp : boxSquareSlice m a k 0 start ≡ v [ZMOD m])
    (hz : (v+boxSquareSlice m a k start size)%m=z%m) :
    boxSquareSlice m a k 0 (start+size) ≡ z [ZMOD m] := by
  have hd := slice_sum m a k 0 (start+size)
  simp only [Nat.zero_add,sum_range_add] at hd
  have L := slice_sum m a k 0 start
  simp only [Nat.zero_add] at L
  have R := slice_sum m a k start size
  exact hd.trans (((L.symm.trans hp).add R.symm).trans hz)

private theorem half_sum (k : ℕ) (f : ℕ → ℤ) (hs : ∀ i≤k, f (k-i)=f i) :
    (∑ i ∈ range (k+1), f i) =
      2*(∑ i ∈ range ((k+1)/2), f i) + (if k%2=0 then f (k/2) else 0) := by
  let n:ℕ:=(k+1)/2
  let t:ℕ:=k+1-n
  have len : k+1=n+t := by dsimp [n,t];omega
  have ref : (∑ i ∈ range t,f (n+i))=(∑ i ∈ range t,f i) := by
    calc
      _ = ∑ i ∈ range t,f (t-1-i) := by
        apply sum_congr rfl; intro i hi
        have hi' := mem_range.mp hi
        calc
          f (n+i) = f (k-(n+i)) := (hs _ (by omega)).symm
          _ = _ := congrArg f (by omega)
      _ = _ := sum_range_reflect f t
  change (∑ i ∈ range (k+1), f i) = 2*(∑ i ∈ range n,f i) + _
  conv_lhs => rw [len,sum_range_add,ref]
  by_cases he : k%2=0
  · have ht : t=n+1 := by dsimp [n,t];omega
    have hn : k/2=n := by dsimp [n];omega
    rw [if_pos he,ht,sum_range_succ,hn];ring
  · have ht : t=n := by dsimp [n,t];omega
    rw [if_neg he,ht];ring

theorem box_square_part_finish (m : ℤ) (a : Array ℤ) (k : ℕ) (v z : ℤ)
    (hp : boxSquareSlice m a k 0 ((k+1)/2) ≡ v [ZMOD m])
    (hz : (2*v+boxSquareDiagonal a k)%m=z%m) : z%m=boxSquareRow m a k := by
  let f (i : ℕ) : ℤ := a[i]?.getD 0*a[k-i]?.getD 0
  have sym (i : ℕ) (hi : i≤k) : f (k-i)=f i := by
    dsimp [f];rw [show k-(k-i)=i by omega,mul_comm]
  have H : boxSquareRow m a k ≡ ∑ i ∈ range (k+1),f i [ZMOD m] := by
    simpa only [boxSquareRow,list_sum] using box_mod_sum_sound m (k+1) f
  rw [half_sum k f sym] at H
  have diag : (if k%2=0 then f (k/2) else 0)=boxSquareDiagonal a k := by
    unfold boxSquareDiagonal;split
    · dsimp [f];rw [show k-k/2=k/2 by omega,pow_two]
    · rfl
  rw [diag] at H
  have L := slice_sum m a k 0 ((k+1)/2)
  simp only [Nat.zero_add] at L
  have e : boxSquareRow m a k ≡ z [ZMOD m] :=
    H.trans ((((Int.ModEq.refl (2:ℤ)).mul (L.symm.trans hp)).add_right _).trans hz)
  change boxSquareRow m a k % m=z%m at e
  exact e.symm.trans (stable m (k+1) f)

end RefinedBMV.AllNCubic.Interior
