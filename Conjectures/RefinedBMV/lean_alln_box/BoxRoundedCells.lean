import BoxMaterialDigits
import BoxCellDivisionData

namespace RefinedBMV.AllNCubic.Interior
open Finset

def BoxSeedLayout.packCells (c : BoxSeedLayout) (rows : ℕ → Array ℤ) : ℤ :=
  boxShiftHorner (c.jetWidth*c.jetStride) (c.qCap+1) fun l =>
    boxShiftHorner c.jetWidth (c.degree+1) fun j => (rows l)[j]?.getD 0

def BoxSeedLayout.sumCellNorms (c : BoxSeedLayout) (rows : ℕ → Array ℤ) (k w : ℕ) (δ : BoxScalarTable) : ℤ :=
  boxShiftHorner w (c.qCap+1) fun l =>
    (∑ j ∈ range (c.degree+1), |(rows l)[j]?.getD 0|) + (c.degree+1:ℕ)*δ k l

private theorem shift_congr (b n : ℕ) {f g : ℕ → ℤ} (h : ∀ i, i<n → f i=g i) :
    boxShiftHorner b n f=boxShiftHorner b n g := by
  have H (u : ℕ → ℤ) : boxShiftHorner b n u = boxHorner ((1 <<< b:ℕ):ℤ) n u := by
    simp only [boxShiftHorner,boxHorner,Int.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat]
    congr 1
    funext i t
    ring
  rw [H,H]
  exact box_horner_congr _ _ h

theorem box_pack_rounded_cells (c : BoxSeedLayout) (src out : ℕ → Array ℤ) (k : ℕ) (m : Bool)
    (h : ∀ l, l<c.qCap+1 → c.roundedCells (src l) (out l) k l m) :
    c.digitWord src k m=c.packCells out := by
  apply shift_congr
  intro l hl
  apply shift_congr
  intro j hj
  exact h l hl ⟨j,hj⟩

theorem box_sum_rounded_cells (c : BoxSeedLayout) (src out : ℕ → Array ℤ) (k w : ℕ) (δ : BoxScalarTable)
    (h : ∀ l, l<c.qCap+1 → c.roundedCells (src l) (out l) k l false) :
    c.digitNorm src k w δ=c.sumCellNorms out k w δ := by
  apply shift_congr
  intro l hl
  congr 1
  apply sum_congr rfl
  intro j hj
  exact congrArg abs (h l hl ⟨j,mem_range.mp hj⟩)

end RefinedBMV.AllNCubic.Interior
