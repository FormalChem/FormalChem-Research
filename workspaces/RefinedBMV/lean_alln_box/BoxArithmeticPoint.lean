import BoxTileEval
import BoxJetCheck

namespace RefinedBMV.AllNCubic.Interior

structure BoxArithmeticTile where
  betaCap : Nat
  qCap : Nat
  degree : Nat
  signedWidth : Nat
  keptWidth : Nat
  lowerWidth : Nat
  upperWidth : Nat
  massWidth : Nat
  signed : Nat → Int
  kept : Nat → Int
  lower : Nat → Int
  upper : Nat → Int
  total : Nat → Int

def BoxArithmeticTile.error (a : BoxArithmeticTile) (k l : Nat) : Int :=
  boxLane a.upperWidth (a.qCap+1) l (a.upper k) - boxLane a.lowerWidth (a.qCap+1) l (a.lower k) +
    boxLane a.massWidth (a.qCap+1) l (a.total k) -
    boxStagePrefixSum a.keptWidth ((3*a.degree+1)*(a.qCap+1)) l (3*a.degree+1) a.degree (a.kept k)

def BoxPointChecked (a : BoxArithmeticTile) (k l : Nat) :=
  ∃ r : BoxIntegerJet, k≤a.betaCap ∧ l≤a.qCap ∧ r.signCheck a.degree=true ∧
    boxStageBlock a.signedWidth ((3*a.degree+1)*(a.qCap+1)) l (3*a.degree+1) a.degree (a.signed k) =
      boxUnsignedBlock a.signedWidth r.coeffs ∧ a.degree<r.coeffs.size ∧
    (∀ v ∈ r.coeffs.toList, 0≤v+((1 <<< a.signedWidth:Nat):Int)/2 ∧
        v+((1 <<< a.signedWidth:Nat):Int)/2 < ((1 <<< a.signedWidth:Nat):Int)) ∧ a.error k l≤r.err

end RefinedBMV.AllNCubic.Interior
