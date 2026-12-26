module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M107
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

theorem s_6_32 : under 2417851639263186281572400 dataR06 dataM107 = true := by decide +kernel
theorem s_7_32 : under 2417851639266297571659339 dataR07 dataM107 = true := by decide +kernel
theorem s_8_32 : under 2417851639270211671818515 dataR08 dataM107 = true := by decide +kernel
theorem s_9_32 : under 2417851639275115452368863 dataR09 dataM107 = true := by decide +kernel
theorem s_10_32 : under 2417851639281278357812848 dataR10 dataM107 = true := by decide +kernel
theorem s_11_32 : under 2417851639289072696557227 dataR11 dataM107 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
