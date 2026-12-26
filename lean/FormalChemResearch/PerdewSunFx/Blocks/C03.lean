module

public import FormalChemResearch.PerdewSunFx.CoarseScan
public import FormalChemResearch.PerdewSunFx.Blocks.W028

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem coarse03 : Coarse.passes (418625093632, 483854909440) (678604832768, 729070698496) word6_17
    420045867888949910459247959945717515088850482634809 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
