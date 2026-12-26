module

public import FormalChemResearch.PerdewSunFx.CoarseScan
public import FormalChemResearch.PerdewSunFx.Blocks.W007

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem coarse01 : Coarse.passes (71538049024, 142740553728) (1089445298176, 1099511627776) word1_24
    84535178921887322123269017830659468264463813926358 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
