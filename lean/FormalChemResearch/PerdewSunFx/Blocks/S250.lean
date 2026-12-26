module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M100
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

theorem s_0_25 : under 2417851639572179454364228 dataR00 dataM100 = true := by decide +kernel
theorem s_1_25 : under 2417851639573712087438203 dataR01 dataM100 = true := by decide +kernel
theorem s_2_25 : under 2417851639578359593175332 dataR02 dataM100 = true := by decide +kernel
theorem s_3_25 : under 2417851639586283005443983 dataR03 dataM100 = true := by decide +kernel
theorem s_4_25 : under 2417851639597769863906173 dataR04 dataM100 = true := by decide +kernel
theorem s_5_25 : under 2417851639613239748507052 dataR05 dataM100 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
