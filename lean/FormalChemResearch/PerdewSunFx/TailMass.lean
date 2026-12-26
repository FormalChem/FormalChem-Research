module

public import FormalChemResearch.PerdewSunFx.MatrixReplay

public section
namespace FormalChemResearch.PerdewSunFx.D128


set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

@[expose] def columnMass (k : ℕ) := ((storedColumn k).map Int.natAbs).sum * (2*(k+1))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mass_checked : ((List.range 258).map columnMass).sum ≤ 250000*2^56 := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128
