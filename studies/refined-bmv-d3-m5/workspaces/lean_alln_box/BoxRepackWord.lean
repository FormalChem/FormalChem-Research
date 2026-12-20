import BoxRoundedRead
import BoxAxisWordCache

namespace RefinedBMV.AllNCubic.Interior

def boxRepackWord (inputWidth outputWidth slots stride d qCap : ℕ) (word : ℤ) : ℤ :=
  boxShiftHorner (outputWidth*stride) (qCap+1) fun l =>
    let col := boxStageBlock inputWidth slots l stride d word
    boxShiftHorner outputWidth (d+1) fun j => boxBlockDigit inputWidth j col

private theorem shift_horner_eq (w n : ℕ) (f : ℕ → ℤ) :
    boxShiftHorner w n f=boxHorner ((1 <<< w:ℕ):ℤ) n f := by
  simp only [boxShiftHorner,boxHorner,Int.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat]
  congr 1; funext i t; ring

theorem box_repack_checked_word (c : BoxSeedLayout) (outWidth : ℕ) (raw word : ℤ) (k : ℕ)
    (hw : 0<c.jetWidth) (hs : c.degree<c.jetStride) (safe : c.roundFits k)
    (checked : c.roundedWord raw k false=word) :
    ({c with jetWidth:=outWidth}:BoxSeedLayout).roundedWord raw k false =
      boxRepackWord c.jetWidth outWidth (c.jetStride*(c.qCap+1)) c.jetStride c.degree c.qCap word := by
  rw [box_round_as_columns]
  unfold boxRepackWord
  rw [shift_horner_eq,box_shift_as_power]
  apply box_horner_congr
  intro l hl
  rw [shift_horner_eq]
  apply box_horner_congr
  intro j hj
  change c.round (boxBlockDigit c.sourceWidth j (c.sourceColumn raw l)) k l j =
    boxBlockDigit c.jetWidth j (boxLaneBlock c.jetWidth _ (c.jetStride*l) (c.degree+1) word)
  rw [box_block_digit_eq_lane _ _ _ _ _ (Nat.le_of_lt_succ hj),←checked,
    box_signed_rounded_lane c raw k l j hw hs safe (Nat.le_of_lt_succ hl) (Nat.le_of_lt_succ hj)]

end RefinedBMV.AllNCubic.Interior
