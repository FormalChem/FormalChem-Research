module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M019
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_21_19 : under 2417851639418294631275662 dataR21 dataM019 = true := by decide +kernel
theorem s_22_19 : under 2417851639663171458878595 dataR22 dataM019 = true := by decide +kernel
theorem s_23_19 : under 2417851641011396895831248 dataR23 dataM019 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
