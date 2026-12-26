module

public import FormalChemResearch.PerdewSunFx.CoarseScan
public import FormalChemResearch.PerdewSunFx.Blocks.W044

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem coarse08 : Coarse.passes (666256801792, 721755832320) (1089445298176, 1099511627776) word10_24
    93460016574053201337706935464073067802698853311618 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
