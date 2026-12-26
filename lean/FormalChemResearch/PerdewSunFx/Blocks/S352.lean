module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M110
public import FormalChemResearch.PerdewSunFx.Blocks.R12
public import FormalChemResearch.PerdewSunFx.Blocks.R13
public import FormalChemResearch.PerdewSunFx.Blocks.R14
public import FormalChemResearch.PerdewSunFx.Blocks.R15
public import FormalChemResearch.PerdewSunFx.Blocks.R16
public import FormalChemResearch.PerdewSunFx.Blocks.R17

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_12_35 : under 2417851639273882473371377 dataR12 dataM110 = true := by decide +kernel
theorem s_13_35 : under 2417851639283089861928563 dataR13 dataM110 = true := by decide +kernel
theorem s_14_35 : under 2417851639295267014031377 dataR14 dataM110 = true := by decide +kernel
theorem s_15_35 : under 2417851639311768303489316 dataR15 dataM110 = true := by decide +kernel
theorem s_16_35 : under 2417851639334816585162361 dataR16 dataM110 = true := by decide +kernel
theorem s_17_35 : under 2417851639368415413144364 dataR17 dataM110 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
