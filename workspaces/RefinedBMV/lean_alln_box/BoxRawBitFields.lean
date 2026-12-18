import BoxNumericRows

namespace RefinedBMV.AllNCubic.Interior
open Finset

private def field (word : Int) (offset width : Nat) : Int :=
  match word with
  | .ofNat n => ((n >>> offset) &&& (2 ^ width - 1) : Nat)
  | .negSucc n => (Int.negSucc n / ((1 <<< offset : Nat) : Int)) % ((1 <<< width : Nat) : Int)

private theorem field_eq (word : Int) (offset width : Nat) :
    field word offset width = (word / ((1 <<< offset : Nat) : Int)) % ((1 <<< width : Nat) : Int) := by
  cases word with
  | ofNat n =>
    simp only [field, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
      Int.natCast_emod, Int.natCast_ediv, Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact congrArg (fun z : Int => z / 2^offset % 2^width) (Int.ofNat_eq_natCast n).symm
  | negSucc n => rfl

def BoxSeedLayout.rawBitRounded (c : BoxSeedLayout) (raw : Int) (k : Nat) (major : Bool) : Int :=
  let x := raw + boxLaneBias c.sourceWidth (c.sourceStride*(c.qCap+1))
  let base : Int := (1 <<< c.jetWidth : Nat)
  boxHorner (base^c.jetStride) (c.qCap+1) fun l =>
    let col := field x (c.sourceWidth*(c.sourceStride*l)) (c.sourceWidth*(c.degree+1))
    boxHorner base (c.degree+1) fun j =>
      let lane := field col (c.sourceWidth*j) c.sourceWidth - c.sourceBase/2
      c.round (if major then (-1)^j*lane else lane) k l j

def BoxSeedLayout.rawBitNorm (c : BoxSeedLayout) (raw : Int) (k w : Nat) (charge : BoxScalarTable) : Int :=
  let x := raw + boxLaneBias c.sourceWidth (c.sourceStride*(c.qCap+1))
  boxHorner ((1 <<< w : Nat) : Int) (c.qCap+1) fun l =>
    let col := field x (c.sourceWidth*(c.sourceStride*l)) (c.sourceWidth*(c.degree+1))
    (∑ j ∈ range (c.degree+1), |c.round (field col (c.sourceWidth*j) c.sourceWidth-c.sourceBase/2) k l j|) +
      (c.degree+1 : Nat)*charge k l

theorem box_raw_bit_rounded (c : BoxSeedLayout) (raw : Int) (k : Nat) (major : Bool) :
    c.roundedWord raw k major = c.rawBitRounded raw k major := by
  simp only [BoxSeedLayout.roundedWord, BoxSeedLayout.rawBitRounded, field_eq, BoxSeedLayout.sourceBase]

theorem box_raw_bit_norm (c : BoxSeedLayout) (raw : Int) (k w : Nat) (charge : BoxScalarTable) :
    c.normWord raw k w charge = c.rawBitNorm raw k w charge := by
  simp only [BoxSeedLayout.normWord, BoxSeedLayout.rawBitNorm, field_eq, BoxSeedLayout.sourceBase]

end RefinedBMV.AllNCubic.Interior
