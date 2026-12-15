import BoxRoundedCells
import BoxRawGridData

namespace RefinedBMV.AllNCubic.Interior
open Finset

private theorem column_eq (w : ℕ) (a : Array ℤ) : boxShiftedColumn w a=boxUnsignedBlock w a := by
  simp only [boxShiftedColumn,boxUnsignedBlock,Int.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  funext z t
  ring

private theorem columns_eq (w : ℕ) (a : Array ℤ) :
    boxShiftedColumns w a=boxColumnPack ((2:ℤ)^w) a := by
  simp only [boxShiftedColumns,boxColumnPack,Int.shiftLeft_eq]
  congr 1
  funext z t
  ring

theorem box_raw_grid_digit (c : BoxSeedLayout) (raw : ℤ) (grid : Array (Array ℤ))
    (T : BoxRawGrid c.sourceWidth c.sourceStride c.degree c.qCap raw grid)
    (l j : ℕ) (hl : l<c.qCap+1) (hj : j≤c.degree) :
    boxBlockDigit c.sourceWidth j (c.sourceColumn raw l)=(boxGridRow grid l)[j]?.getD 0 := by
  have hs : l<grid.size := hl.trans_le T.size_ok
  have he := box_material_column c raw (boxGridColumns c.sourceWidth grid) T.stride_ok
    (by simpa [boxGridColumns] using T.size_ok) T.bounds (T.packed.trans (columns_eq ..)) l hl
  have hget : (boxGridColumns c.sourceWidth grid)[l]?.getD 0 = boxUnsignedBlock c.sourceWidth (boxGridRow grid l) := by
    simp [boxGridColumns,boxGridRow,hs,column_eq]
  rw [he,hget]
  let b : ℤ := (1 <<< c.sourceWidth:ℕ)
  have hb : 0<b := by
    dsimp [b]
    exact_mod_cast (show 0<(1 <<< c.sourceWidth:ℕ) by simp [Nat.shiftLeft_eq])
  let v := boxUnsignedBlock c.sourceWidth (boxGridRow grid l)
  have read := box_cell_digit b v hb 0 c.degree j hj
  simp only [pow_zero,Int.ediv_one,Nat.zero_add] at read
  have he' : (2:ℤ)^(c.sourceWidth*(c.degree+1)) = b^(c.degree+1) := by
    simp only [b,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  rw [he']
  change ((v % b^(c.degree+1))/((1 <<< (c.sourceWidth*j):ℕ):ℤ))%b-b/2=_
  rw [box_shift_as_power]
  change ((v % b^(c.degree+1))/b^j)%b-b/2=_
  rw [read]
  have hp := box_unsigned_read c.sourceWidth (boxGridRow grid l) j (hj.trans_lt (T.digits l hl).1) (T.digits l hl).2
  simpa only [boxBlockDigit,box_shift_as_power,b,v] using hp

private theorem shift_horner (w n : ℕ) (f : ℕ → ℤ) :
    boxShiftHorner w n f=boxHorner ((1 <<< w:ℕ):ℤ) n f := by
  simp only [boxShiftHorner,boxHorner,Int.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  funext i t
  ring

theorem box_raw_grid_word (c : BoxSeedLayout) (raw : ℤ) (grid : Array (Array ℤ)) (k : ℕ) (m : Bool)
    (T : BoxRawGrid c.sourceWidth c.sourceStride c.degree c.qCap raw grid) :
    c.roundedWord raw k m=c.digitWord (boxGridRow grid) k m := by
  rw [box_round_as_columns]
  unfold BoxSeedLayout.digitWord
  rw [shift_horner,box_shift_as_power]
  apply box_horner_congr
  intro l hl
  unfold BoxSeedLayout.roundColumn
  rw [shift_horner]
  apply box_horner_congr
  intro j hj
  change c.round (if m then (-1)^j*boxBlockDigit c.sourceWidth j (c.sourceColumn raw l) else
    boxBlockDigit c.sourceWidth j (c.sourceColumn raw l)) k l j=_
  rw [box_raw_grid_digit c raw grid T l j hl (by omega)]

theorem box_raw_grid_norm (c : BoxSeedLayout) (raw : ℤ) (grid : Array (Array ℤ)) (k w : ℕ) (δ : BoxScalarTable)
    (T : BoxRawGrid c.sourceWidth c.sourceStride c.degree c.qCap raw grid) :
    c.normWord raw k w δ=c.digitNorm (boxGridRow grid) k w δ := by
  rw [box_norm_as_columns]
  unfold BoxSeedLayout.digitNorm
  rw [shift_horner]
  apply box_horner_congr
  intro l hl
  apply congrArg (fun z : ℤ => z+(c.degree+1:ℕ)*δ k l)
  apply sum_congr rfl
  intro j hj
  change |c.round (boxBlockDigit c.sourceWidth j (c.sourceColumn raw l)) k l j|=_
  rw [box_raw_grid_digit c raw grid T l j hl (Nat.le_of_lt_succ (mem_range.mp hj))]

end RefinedBMV.AllNCubic.Interior
