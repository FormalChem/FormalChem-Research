module
public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M100
public import FormalChemResearch.PerdewSunFx.Blocks.R00

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem first_limit : under (2^81+19*2^44) dataR00 dataM100 = true := by decide +kernel
end FormalChemResearch.PerdewSunFx.D128.Blocks
