module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M104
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

theorem s_6_29 : under 2417851639295271355186478 dataR06 dataM104 = true := by decide +kernel
theorem s_7_29 : under 2417851639300320256733810 dataR07 dataM104 = true := by decide +kernel
theorem s_8_29 : under 2417851639306671932661759 dataR08 dataM104 = true := by decide +kernel
theorem s_9_29 : under 2417851639314629630117345 dataR09 dataM104 = true := by decide +kernel
theorem s_10_29 : under 2417851639324630594978455 dataR10 dataM104 = true := by decide +kernel
theorem s_11_29 : under 2417851639337278997360517 dataR11 dataM104 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
