module

public import FormalChemResearch.PerdewSunFx.CoarseScan
public import FormalChemResearch.PerdewSunFx.Blocks.W037

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem coarse04 : Coarse.passes (547071459328, 607939198976) (1089445298176, 1099511627776) word8_24
    91407567610615529056612496410144697474904177266165 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
