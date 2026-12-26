module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M102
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

theorem s_6_27 : under 2417851639351860022138042 dataR06 dataM102 = true := by decide +kernel
theorem s_7_27 : under 2417851639360326302461952 dataR07 dataM102 = true := by decide +kernel
theorem s_8_27 : under 2417851639370977147686112 dataR08 dataM102 = true := by decide +kernel
theorem s_9_27 : under 2417851639384321059576701 dataR09 dataM102 = true := by decide +kernel
theorem s_10_27 : under 2417851639401091236461707 dataR10 dataM102 = true := by decide +kernel
theorem s_11_27 : under 2417851639422300784560884 dataR11 dataM102 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
