module

public import FormalChemResearch.PerdewSunFx.CoarseScan
public import FormalChemResearch.PerdewSunFx.Blocks.W060

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem coarse12 : Coarse.passes (949187772416, 983346184192) (331383570432, 370776473600) word16_9
    1301993390112156731041257016179220117327432122284900 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
