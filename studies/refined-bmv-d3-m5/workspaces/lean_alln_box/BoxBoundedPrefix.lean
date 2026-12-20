import BoxPrefixSlices
import BoxPrefixProduct
import BoxSecondPieceSound

namespace RefinedBMV.AllNCubic.Interior

private theorem sums (m : Int) (xs : List Nat) (f g : Nat → Int)
    (h : ∀ i, f i ≡ g i [ZMOD m]) : (xs.map f).sum ≡ (xs.map g).sum [ZMOD m] := by
  induction xs with
  | nil => rfl
  | cons i t ih => exact (h i).add ih

private theorem slice (m : Int) (sq other : Array Int) (k start size : Nat) :
    boxSecondSlice sq other k start size ≡ boxPrefixSlice m sq other k start size [ZMOD m] := by
  unfold boxSecondSlice boxPrefixSlice
  apply sums
  intro j
  let a := sq[start+j]?.getD 0
  let b := other[k-(start+j)]?.getD 0
  change (if b=0 then 0 else a*b) ≡ boxPrefixProduct m a b [ZMOD m]
  have prod : a*b ≡ boxPrefixProduct m a b [ZMOD m] := by
    have h := ((Int.mod_modEq a m).mul (Int.mod_modEq b m)).symm
    by_cases hz : b%m=0 <;> simpa [boxPrefixProduct,hz] using h
  by_cases hz : b=0 <;> simpa [hz] using prod

theorem box_second_prefix_join (m : Int) (sq other : Array Int) (k start size : Nat) (v z : Int)
    (hp : boxSecondSlice sq other k 0 start ≡ v [ZMOD m])
    (h : (v+boxPrefixSlice m sq other k start size)%m=z%m) :
    boxSecondSlice sq other k 0 (start+size) ≡ z [ZMOD m] :=
  box_second_part_join m sq other k start size v z hp
    (((slice m sq other k start size).add_left v).trans h)

theorem box_f1_prefix_of_word (large small : Int) (hd : small ∣ large)
    (g h p q : Array Int) (k : Nat) (signed : Bool) (value : Int)
    (hv : boxStageF1 small g h p q k signed=value) :
    boxStageF1 large g h p q k signed ≡ value [ZMOD small] := by
  rw [←hv]
  exact (box_prefix_f1_mod large small hd g h p q k signed).trans
    (box_prefix_f1_mod small small (dvd_refl _) g h p q k signed).symm

end RefinedBMV.AllNCubic.Interior
