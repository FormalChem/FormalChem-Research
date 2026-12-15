import BoxBitNorm
import BoxListColumns

namespace RefinedBMV.AllNCubic.Interior

def BoxSeedLayout.maskedColumn (c : BoxSeedLayout) (col : Int) (k : Nat) (major : Bool)
    (l : Nat) : Int :=
  let mask := 2^c.sourceWidth-1
  boxHorner ((1 <<< c.jetWidth : Nat) : Int) (c.degree+1) fun j =>
    let z := ((((col.toNat >>> (c.sourceWidth*j)) &&& mask : Nat) : Int) - c.sourceBase/2)
    c.round (if major then (-1)^j*z else z) k l j

private theorem masked_column (c : BoxSeedLayout) (col : Int) (hc : 0 ≤ col) (k l : Nat)
    (major : Bool) : c.maskedColumn col k major l = c.materialRound col k major l := by
  unfold BoxSeedLayout.maskedColumn BoxSeedLayout.materialRound
  apply congrArg (boxHorner _ _)
  funext j
  simp only [BoxSeedLayout.sourceBase, box_masked_digit_eq _ _ _ hc, boxBlockDigit]

def BoxSeedLayout.maskedListRound (c : BoxSeedLayout) (k : Nat) (major : Bool)
    (xs : List Int) : Int :=
  xs.zipIdx.foldr (fun p acc =>
    c.maskedColumn (p.1 % ((2 : Int)^(c.sourceWidth*(c.degree+1)))) k major p.2 +
      (((1 <<< c.jetWidth : Nat) : Int)^c.jetStride)*acc) 0

theorem box_list_masked_round (c : BoxSeedLayout) (k : Nat) (major : Bool) (xs : List Int) :
    c.listRound k major xs = c.maskedListRound k major xs := by
  have h (x : Int) (l : Nat) :
      c.maskedColumn (x % ((2 : Int)^(c.sourceWidth*(c.degree+1)))) k major l =
        c.materialRound (x % ((2 : Int)^(c.sourceWidth*(c.degree+1)))) k major l :=
    masked_column _ _ (Int.emod_nonneg _ (by positivity)) _ _ _
  simp only [BoxSeedLayout.listRound, BoxSeedLayout.maskedListRound, h]

end RefinedBMV.AllNCubic.Interior
