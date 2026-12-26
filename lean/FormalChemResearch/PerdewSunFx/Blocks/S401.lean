module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M115
public import FormalChemResearch.PerdewSunFx.Blocks.R08
public import FormalChemResearch.PerdewSunFx.Blocks.R09
public import FormalChemResearch.PerdewSunFx.Blocks.R10
public import FormalChemResearch.PerdewSunFx.Blocks.R11
public import FormalChemResearch.PerdewSunFx.Blocks.R12
public import FormalChemResearch.PerdewSunFx.Blocks.R13

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_8_40 : under 2417851639238862703076170 dataR08 dataM115 = true := by decide +kernel
theorem s_9_40 : under 2417851639241140689312657 dataR09 dataM115 = true := by decide +kernel
theorem s_10_40 : under 2417851639244003585324017 dataR10 dataM115 = true := by decide +kernel
theorem s_11_40 : under 2417851639247624342044249 dataR11 dataM115 = true := by decide +kernel
theorem s_12_40 : under 2417851639252249219680008 dataR12 dataM115 = true := by decide +kernel
theorem s_13_40 : under 2417851639258255104122262 dataR13 dataM115 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
