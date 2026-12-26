module

public import FormalChemResearch.PerdewSunFx.MatrixReplay

public section
namespace FormalChemResearch.PerdewSunFx.D128

set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false

theorem matrix_block4 : evaluateColumns 184 38 = true := by decide +kernel

theorem matrix_block5 : evaluateColumns 222 36 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128
