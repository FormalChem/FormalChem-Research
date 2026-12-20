import BoxPlainSquare
import BoxSquarePieceSound

namespace RefinedBMV.AllNCubic.Interior

theorem box_plain_square_mod (m : ℤ) (a : Array ℤ) (k start size : ℕ) :
    boxSquareSlice m a k start size ≡ boxPlainSquareSlice a k start size [ZMOD m] :=
  box_mod_sum_sound m size (fun j => (a[start+j]?.getD 0)*(a[k-(start+j)]?.getD 0))

theorem box_square_plain_join (m : ℤ) (a : Array ℤ) (k start size : ℕ) (v z : ℤ)
    (hp : boxSquareSlice m a k 0 start ≡ v [ZMOD m])
    (hz : (v+boxPlainSquareSlice a k start size)%m=z%m) :
    boxSquareSlice m a k 0 (start+size) ≡ z [ZMOD m] :=
  box_square_part_join m a k start size v z hp
    (((box_plain_square_mod m a k start size).add_left v).trans hz)

end RefinedBMV.AllNCubic.Interior
