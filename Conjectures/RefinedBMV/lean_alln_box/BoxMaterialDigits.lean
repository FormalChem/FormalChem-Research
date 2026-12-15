import BoxMaterialColumns
import BoxBlockSound
import BoxAxisWordCache

namespace RefinedBMV.AllNCubic.Interior
open Finset

private theorem shift_horner (w n : ℕ) (f : ℕ → ℤ) :
    boxShiftHorner w n f = boxHorner ((1 <<< w:ℕ):ℤ) n f := by
  simp only [boxShiftHorner,boxHorner,Int.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  funext i t
  ring

def boxDigitCheck (w d : ℕ) (col : ℤ) (a : Array ℤ) : Prop :=
  col=boxUnsignedBlock w a ∧ d<a.size ∧
    ∀ z ∈ a.toList, 0≤z+((1 <<< w:ℕ):ℤ)/2 ∧ z+((1 <<< w:ℕ):ℤ)/2<((1 <<< w:ℕ):ℤ)

instance (w d : ℕ) (col : ℤ) (a : Array ℤ) : Decidable (boxDigitCheck w d col a) := by
  unfold boxDigitCheck; infer_instance

theorem box_material_jet_input (c : BoxSeedLayout) (col : ℤ) (a : Array ℤ)
    (h : boxDigitCheck c.sourceWidth c.degree col a) (j : ℕ) (hj : j≤c.degree) :
    boxBlockDigit c.sourceWidth j col = a[j]?.getD 0 := by
  rw [h.1]
  exact box_unsigned_read _ _ _ (hj.trans_lt h.2.1) h.2.2

def BoxSeedLayout.digitWord (c : BoxSeedLayout) (data : ℕ → Array ℤ) (k : ℕ) (m : Bool) : ℤ :=
  boxShiftHorner (c.jetWidth*c.jetStride) (c.qCap+1) fun l =>
    boxShiftHorner c.jetWidth (c.degree+1) fun j =>
      let v:=(data l)[j]?.getD 0
      c.round (if m then (-1)^j*v else v) k l j

def BoxSeedLayout.digitNorm (c : BoxSeedLayout) (data : ℕ → Array ℤ) (k w : ℕ) (δ : BoxScalarTable) : ℤ :=
  boxShiftHorner w (c.qCap+1) fun l =>
    (∑ j ∈ range (c.degree+1), |c.round ((data l)[j]?.getD 0) k l j|) + (c.degree+1:ℕ)*δ k l

theorem box_material_digit_word (c : BoxSeedLayout) (raw : ℤ) (k : ℕ) (m : Bool)
    (data : ℕ → Array ℤ) (col : ℕ → ℤ)
    (hc : ∀ l, l<c.qCap+1 → c.sourceColumn raw l=col l)
    (hd : ∀ l, l<c.qCap+1 → boxDigitCheck c.sourceWidth c.degree (col l) (data l)) :
    c.roundedWord raw k m = c.digitWord data k m := by
  rw [box_material_round c raw k m _ hc]
  unfold BoxSeedLayout.digitWord
  rw [shift_horner,box_shift_as_power]
  apply box_horner_congr
  intro l hl
  unfold BoxSeedLayout.materialRound
  rw [shift_horner]
  apply box_horner_congr
  intro j hj
  have hs := box_material_jet_input c _ _ (hd l hl) j (by omega)
  change c.round (if m then (-1)^j*boxBlockDigit c.sourceWidth j (col l) else
    boxBlockDigit c.sourceWidth j (col l)) k l j=_
  rw [hs]

theorem box_material_digit_norm (c : BoxSeedLayout) (raw : ℤ) (k w : ℕ) (δ : BoxScalarTable)
    (data : ℕ → Array ℤ) (col : ℕ → ℤ)
    (hc : ∀ l, l<c.qCap+1 → c.sourceColumn raw l=col l)
    (hd : ∀ l, l<c.qCap+1 → boxDigitCheck c.sourceWidth c.degree (col l) (data l)) :
    c.normWord raw k w δ=c.digitNorm data k w δ := by
  rw [box_material_norm c raw k w δ _ hc]
  unfold BoxSeedLayout.digitNorm
  rw [shift_horner]
  apply box_horner_congr
  intro l hl
  unfold BoxSeedLayout.materialNorm
  congr 1
  apply sum_congr rfl
  intro j hj
  have hs := box_material_jet_input c _ _ (hd l hl) j (Nat.le_of_lt_succ (mem_range.mp hj))
  change |c.round (boxBlockDigit c.sourceWidth j (col l)) k l j|=_
  rw [hs]

end RefinedBMV.AllNCubic.Interior
