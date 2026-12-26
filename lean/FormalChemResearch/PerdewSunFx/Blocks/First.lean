module

public import FormalChemResearch.PerdewSunFx.SimpleCheck
public import FormalChemResearch.PerdewSunFx.Blocks.M100
public import FormalChemResearch.PerdewSunFx.Blocks.R00
public import FormalChemResearch.PerdewSunFx.ContractCache

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem corner : blockGrid dataR00 dataM100 0 0 = 2 := by decide +kernel


end FormalChemResearch.PerdewSunFx.D128.Blocks
