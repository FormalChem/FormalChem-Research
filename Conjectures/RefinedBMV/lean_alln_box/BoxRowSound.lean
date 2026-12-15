import BoxPacked
import BoxRowLiteral
import Mathlib.Data.Int.ModEq

namespace RefinedBMV.AllNCubic.Interior
open Polynomial

private theorem fold_mod (m : ℤ) (f : ℕ → ℤ) (l : List ℕ) (a : ℤ) :
    l.foldl (fun acc i => (acc+f i)%m) a ≡ a+(l.map f).sum [ZMOD m] := by
  induction l generalizing a with
  | nil => simp
  | cons i t ih =>
    have h : (a+f i)%m ≡ a+f i [ZMOD m] := Int.emod_emod _ _
    exact (ih _).trans <| by simpa [add_assoc] using h.add_right ((t.map f).sum)

private theorem map_mod {m : ℤ} {f g : ℕ → ℤ} (l : List ℕ) (h : ∀ i ∈ l, f i ≡ g i [ZMOD m]) :
    (l.map f).sum ≡ (l.map g).sum [ZMOD m] := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem box_mod_sum_sound (m : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    boxModSum m n f ≡ ((List.range n).map f).sum [ZMOD m] := by
  simpa [boxModSum] using fold_mod m f (List.range n) 0

def boxIntCauchy (f g : ℕ → ℤ) (k : ℕ) :=
  ((List.range (k+1)).map fun i => f i * g (k-i)).sum

theorem box_row_triple_sound (m : ℤ) (a h : Array ℤ) (u v : ℕ → ℤ) (k : ℕ)
    (ha : ∀ i ≤ k, a[i]?.getD 0 ≡ u i [ZMOD m])
    (hh : ∀ i ≤ k, h[i]?.getD 0 ≡ v i [ZMOD m]) :
    boxRowTriple m a h k ≡ boxIntCauchy (boxIntCauchy u u) v k [ZMOD m] := by
  apply (box_mod_sum_sound ..).trans
  apply map_mod
  intro i hi
  have hik := Nat.le_of_lt_succ (List.mem_range.mp hi)
  have hs : boxModSum m (i+1) (fun j => a[j]?.getD 0 * a[i-j]?.getD 0) ≡ boxIntCauchy u u i [ZMOD m] := by
    apply (box_mod_sum_sound ..).trans
    apply map_mod
    intro j hj
    have hji := Nat.le_of_lt_succ (List.mem_range.mp hj)
    exact (ha j (hji.trans hik)).mul (ha (i-j) ((Nat.sub_le ..).trans hik))
  have hp := hs.mul (hh (k-i) (Nat.sub_le ..))
  by_cases hz : h[k-i]?.getD 0 = 0 <;> simpa [hz] using hp

theorem box_packed_digit_modEq (b h : ℤ) (hb : 0 < b) (j : ℕ) (x y : ℤ)
    (hxy : x ≡ y [ZMOD b^(j+1)]) : boxPackedDigit b h j x = boxPackedDigit b h j y := by
  obtain ⟨u,hu⟩ := hxy.dvd
  have hy : y + boxBias b h (j+1) = x + boxBias b h (j+1) + (u*b)*b^j := by
    rw [pow_succ] at hu
    linear_combination hu
  unfold boxPackedDigit
  rw [hy,Int.add_mul_ediv_right _ _ (pow_ne_zero _ hb.ne'),Int.add_mul_emod_self_right]

end RefinedBMV.AllNCubic.Interior
