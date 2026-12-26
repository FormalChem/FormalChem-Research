module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M008
public import FormalChemResearch.PerdewSunFx.Blocks.R19
public import FormalChemResearch.PerdewSunFx.Blocks.R20
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_19_8 : under 2417851639240858454351854 dataR19 dataM008 = true := by decide +kernel
theorem s_20_8 : under 2417851639256260661838472 dataR20 dataM008 = true := by decide +kernel
theorem s_21_8 : under 2417851639289038759900848 dataR21 dataM008 = true := by decide +kernel
theorem s_22_8 : under 2417851639380733559626489 dataR22 dataM008 = true := by decide +kernel
theorem s_23_8 : under 2417851639885580272304614 dataR23 dataM008 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
