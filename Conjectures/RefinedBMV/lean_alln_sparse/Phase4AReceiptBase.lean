import Phase4ARectIndex
import Phase4AAxisBase

namespace RefinedBMV.AllNCubic.Interior
open Phase4ARatio

def phase4aWordDigit (w j : Nat) := (w >>> (5*j)) % 32

def phase4aBetaAxis (w : Nat) : NumericAxis :=
  ⟨-(phase4aWordDigit w 0 : Int),phase4aWordDigit w 2,phase4aWordDigit w 4⟩

def phase4aGapAxis (w : Nat) : NumericAxis :=
  ⟨-(phase4aWordDigit w 1 : Int),phase4aWordDigit w 3,phase4aWordDigit w 5⟩

def phase4aSameAxis (a b : NumericAxis) :=
  a.rate == b.rate && a.step == b.step && a.degree == b.degree

def phase4aWitnessMatches (w : Witness) (k s : Nat) (a p : NumericAxis) :=
  w.k == k && w.s == s && phase4aSameAxis w.a a && phase4aSameAxis w.p p

def phase4aOwner (i : Nat) := (phase4aReceipt i >>> 2) % 16
def phase4aNegative (i : Nat) := phase4aReceipt i % 4 == 2
def phase4aDebit (i : Nat) := phase4aReceipt i >>> 30
def phase4aBetaId (i : Nat) := (phase4aReceipt i >>> 6) % 4096
def phase4aGapId (i : Nat) := (phase4aReceipt i >>> 18) % 4096

def phase4aRecordOK (bank : Nat → Witness) (i : Nat) : Bool :=
  let w := phase4aOrigWord i
  if phase4aNegative i then
    let owner := phase4aOwner i
    let a := phase4aAnchorWord owner
    let b := bank (phase4aBetaId i)
    let q := bank (phase4aGapId i)
    decide (owner < 11 ∧ (w >>> 35) % 2 = 1 ∧
      phase4aWitnessMatches b 392 20 (phase4aBetaAxis w) (phase4aBetaAxis a) = true ∧
      phase4aWitnessMatches q 53 4 (phase4aGapAxis w) (phase4aGapAxis a) = true ∧
      (w >>> 36)*b.numerator*q.numerator ≤ phase4aDebit i*(a >>> 36)*22^phase4aWordDigit w 6*2^96)
  else decide ((w >>> 35) % 2 = 0 ∧ 0 ≤ lo (phase4aBetaAxis w) 20 ∧ 0 ≤ lo (phase4aGapAxis w) 4)

def phase4aPaidTo (i a : Nat) : Nat :=
  if phase4aNegative i && phase4aOwner i == a then phase4aDebit i else 0

end RefinedBMV.AllNCubic.Interior
