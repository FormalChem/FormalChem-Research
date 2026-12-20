namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip

def smallDigits (B : Int) : Nat → Int → Bool
  | 0, p => p == 0
  | n+1, p => decide (2*(p%B) < B) && smallDigits B n (p/B)

end RefinedBMV.AllNCubic.Interior.Phase4AStrip
