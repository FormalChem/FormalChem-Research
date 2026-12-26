module

public import FormalChemResearch.PerdewSunFx.BasisReplay


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks

@[expose] def weights : List ℤ := preparedWeights

theorem weights_certified : weights = basisData ∧ fitsBasis = true := basis_equal

end Blocks

end FormalChemResearch.PerdewSunFx.D128
