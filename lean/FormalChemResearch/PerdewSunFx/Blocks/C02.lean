module

public import FormalChemResearch.PerdewSunFx.CoarseScan
public import FormalChemResearch.PerdewSunFx.Blocks.W012

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem coarse02 : Coarse.passes (142740553728, 213339078656) (1089445298176, 1099511627776) word2_24
    65574525755149579129528246722923277549507644958215 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
