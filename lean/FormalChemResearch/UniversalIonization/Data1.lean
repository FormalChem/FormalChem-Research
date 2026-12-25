module

public import FormalChemResearch.UniversalIonization.Enclosure

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace UniversalIonization.Certificate

def data1 : Data := ⟨2, 91/100, 4,
  [(27/1000, 111/20)]⟩

def knots1 : List ℚ := [
  1/8, 3/16, 7/32, 1/4, 9/32, 5/16, 11/32, 3/8, 7/16, 1/2,
  9/16, 5/8, 11/16, 3/4, 13/16, 27/32, 7/8, 29/32, 15/16, 31/32,
  1/1, 17/16, 9/8, 5/4, 3/2, 2/1, 5/2, 3/1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked1 : check data1 0 knots1 = true := by decide +kernel

end UniversalIonization.Certificate
