module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M101
public import FormalChemResearch.PerdewSunFx.Blocks.R00
public import FormalChemResearch.PerdewSunFx.Blocks.R01
public import FormalChemResearch.PerdewSunFx.Blocks.R02
public import FormalChemResearch.PerdewSunFx.Blocks.R03
public import FormalChemResearch.PerdewSunFx.Blocks.R04
public import FormalChemResearch.PerdewSunFx.Blocks.R05

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_0_26 : under 2417851639391753871053883 dataR00 dataM101 = true := by decide +kernel
theorem s_1_26 : under 2417851639392519469393554 dataR01 dataM101 = true := by decide +kernel
theorem s_2_26 : under 2417851639394841044424379 dataR02 dataM101 = true := by decide +kernel
theorem s_3_26 : under 2417851639398799037619497 dataR03 dataM101 = true := by decide +kernel
theorem s_4_26 : under 2417851639404537084067807 dataR04 dataM101 = true := by decide +kernel
theorem s_5_26 : under 2417851639412264777125229 dataR05 dataM101 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
