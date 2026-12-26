module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M110
public import FormalChemResearch.PerdewSunFx.Blocks.R06
public import FormalChemResearch.PerdewSunFx.Blocks.R07
public import FormalChemResearch.PerdewSunFx.Blocks.R08
public import FormalChemResearch.PerdewSunFx.Blocks.R09
public import FormalChemResearch.PerdewSunFx.Blocks.R10
public import FormalChemResearch.PerdewSunFx.Blocks.R11

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_6_35 : under 2417851639248356898977321 dataR06 dataM110 = true := by decide +kernel
theorem s_7_35 : under 2417851639250572645484950 dataR07 dataM110 = true := by decide +kernel
theorem s_8_35 : under 2417851639253360123835044 dataR08 dataM110 = true := by decide +kernel
theorem s_9_35 : under 2417851639256852416204124 dataR09 dataM110 = true := by decide +kernel
theorem s_10_35 : under 2417851639261241411068886 dataR10 dataM110 = true := by decide +kernel
theorem s_11_35 : under 2417851639266792252799985 dataR11 dataM110 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
