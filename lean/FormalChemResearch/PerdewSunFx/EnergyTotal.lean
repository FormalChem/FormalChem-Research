module

public import FormalChemResearch.PerdewSunFx.EnergyInt

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset Polynomial MeasureTheory Real Set

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

theorem energy_total : (factors.map fun r => r.weight * energyInt r).sum = weightedNorm := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128
