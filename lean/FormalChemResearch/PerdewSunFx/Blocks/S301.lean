module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M105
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

theorem s_6_30 : under 2417851639281070349781809 dataR06 dataM105 = true := by decide +kernel
theorem s_7_30 : under 2417851639285261655328204 dataR07 dataM105 = true := by decide +kernel
theorem s_8_30 : under 2417851639290534448686551 dataR08 dataM105 = true := by decide +kernel
theorem s_9_30 : under 2417851639297140468069075 dataR09 dataM105 = true := by decide +kernel
theorem s_10_30 : under 2417851639305442689670887 dataR10 dataM105 = true := by decide +kernel
theorem s_11_30 : under 2417851639315942660518009 dataR11 dataM105 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
