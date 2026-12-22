import Conjectures.FancherHorowitz.FixedWDAndSI1.K5Orbital.Normals

namespace FancherHorowitz.FixedWDAndSI1.K5Orbital

set_option maxRecDepth 16384
set_option maxHeartbeats 80000000

/-- Each check compares all 193 chosen trees with all 124 alternatives at one root. -/
theorem allMargins (r : V) : margins r = true := by
  fin_cases r <;> decide +kernel

theorem representative_dominates (k : Rep) :
    IntegerDominates (family (rep k)) (fun v w => coeff (normal k) v w) :=
  dominates_of_margins allMargins k

end FancherHorowitz.FixedWDAndSI1.K5Orbital
