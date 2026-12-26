module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M107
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

theorem s_12_32 : under 2417851639299028588579184 dataR12 dataM107 = true := by decide +kernel
theorem s_13_32 : under 2417851639311957349448685 dataR13 dataM107 = true := by decide +kernel
theorem s_14_32 : under 2417851639329056170317492 dataR14 dataM107 = true := by decide +kernel
theorem s_15_32 : under 2417851639352226825505451 dataR15 dataM107 = true := by decide +kernel
theorem s_16_32 : under 2417851639384590586451669 dataR16 dataM107 = true := by decide +kernel
theorem s_17_32 : under 2417851639431769133308562 dataR17 dataM107 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
