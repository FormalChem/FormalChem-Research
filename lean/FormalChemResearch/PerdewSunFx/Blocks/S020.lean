module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_22_2 : under 2417851639253022172493830 dataR22 dataM002 = true := by decide +kernel
theorem s_23_2 : under 2417851639376514020826604 dataR23 dataM002 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
