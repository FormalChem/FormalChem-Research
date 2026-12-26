module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M113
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

theorem s_6_38 : under 2417851639239676976730402 dataR06 dataM113 = true := by decide +kernel
theorem s_7_38 : under 2417851639241368544393275 dataR07 dataM113 = true := by decide +kernel
theorem s_8_38 : under 2417851639243496589375741 dataR08 dataM113 = true := by decide +kernel
theorem s_9_38 : under 2417851639246162710622234 dataR09 dataM113 = true := by decide +kernel
theorem s_10_38 : under 2417851639249513401579066 dataR10 dataM113 = true := by decide +kernel
theorem s_11_38 : under 2417851639253751081449811 dataR11 dataM113 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
