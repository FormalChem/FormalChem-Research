import Phase4AWordRun
namespace RefinedBMV.AllNCubic.Interior

def phase4aFitsSpan (m r w : Nat) : Bool :=
  let d := phase4aWordDigit w
  decide (d 0 = m ∧ d 1 = r ∧ d 6 < 15 ∧ d 5 < 11 ∧ d 4 < 19 ∧ d 3 < 10 ∧ d 2 < 17)

def phase4aSpanWords (s n : Nat) := (List.range' s n).map phase4aOrigWord

structure Phase4ASpanRecord (s n m r cost : Nat) : Prop where
  exponents : (phase4aSpanWords s n).all (phase4aFitsSpan m r) = true
  mass : ((phase4aSpanWords s n).map (fun w => (phase4aWordCoefficient w).natAbs)).sum = cost

end RefinedBMV.AllNCubic.Interior
