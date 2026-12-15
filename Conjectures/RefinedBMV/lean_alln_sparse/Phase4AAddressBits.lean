namespace RefinedBMV.AllNCubic.Interior.Phase4AAddresses

/-- Bit i records occurrence of i. List lengths are checked separately to preserve multiplicities. -/
def bits : List Nat → Nat
  | [] => 0
  | i :: rest => (1 <<< i) ||| bits rest

end RefinedBMV.AllNCubic.Interior.Phase4AAddresses
