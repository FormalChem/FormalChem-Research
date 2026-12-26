module

public import FormalChemResearch.PerdewSunFx.Moments

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset Polynomial MeasureTheory Real Set

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

@[expose] def energyInt (r : Row) :=
  ((List.range 128).map fun j =>
    (r.coefficients[j]?.getD 0).natAbs^2 * (j+1) * (j+2) * (j+3)).sum

end FormalChemResearch.PerdewSunFx.D128
