import PackedIdentity
import Phase4AReceiptBase
namespace RefinedBMV.AllNCubic.Interior

def phase4aPosition (w : Nat) :=
  let d := phase4aWordDigit w
  d 6 + 15*(d 5 + 11*(d 4 + 19*(d 3+10*d 2)))

def phase4aWordCoefficient (w : Nat) : Int :=
  if (w >>> 35) % 2 = 0 then (w >>> 36 : Nat) else -((w >>> 36 : Nat):Int)

/-- A signed packed integer with the common low-order zero digits omitted. -/
structure Phase4ARun where
  first : Nat
  digits : Int

def Phase4ARun.packed (r : Phase4ARun) := Phase4A.shift r.digits (44*r.first)

def Phase4ARun.join (a b : Phase4ARun) : Phase4ARun :=
  let lo := min a.first b.first
  ⟨lo,Phase4A.shift a.digits (44*(a.first-lo))+Phase4A.shift b.digits (44*(b.first-lo))⟩

def phase4aRunWord (w : Nat) : Phase4ARun := ⟨phase4aPosition w,phase4aWordCoefficient w⟩

def phase4aRunLeaf (start count : Nat) : Phase4ARun :=
  if count = 0 then ⟨0,0⟩ else phase4aRunWord (phase4aOrigWord start)

def phase4aRunAux : Nat → Nat → Nat → Phase4ARun
  | 0, start, count => phase4aRunLeaf start count
  | fuel+1, start, count =>
    if count ≤ 1 then phase4aRunLeaf start count
    else
      let n := count / 2
      (phase4aRunAux fuel start n).join (phase4aRunAux fuel (start+n) (count-n))

def phase4aRun (start count : Nat) := phase4aRunAux count start count

end RefinedBMV.AllNCubic.Interior
