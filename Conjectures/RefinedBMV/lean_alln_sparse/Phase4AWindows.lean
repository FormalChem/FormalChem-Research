import Phase4AReceiptBase
import Phase4ABank

namespace RefinedBMV.AllNCubic.Interior

def phase4aReceiptMass (i : Nat) : Nat :=
  if phase4aNegative i then phase4aDebit i * (2^128)^phase4aOwner i else 0

structure Phase4AWindow (start count total : Nat) : Prop where
  valid : (List.range' start count).all (phase4aRecordOK Phase4ARatio.rectWitness) = true
  budget : ((List.range' start count).map phase4aReceiptMass).sum = total

theorem Phase4AWindow.join {s n m a b : Nat} (left : Phase4AWindow s n a)
    (right : Phase4AWindow (s+n) m b) : Phase4AWindow s (n+m) (a+b) := by
  constructor
  · rw [← List.range'_append_1,List.all_append,left.valid,right.valid]; rfl
  · rw [← List.range'_append_1,List.map_append,List.sum_append,left.budget,right.budget]

end RefinedBMV.AllNCubic.Interior
