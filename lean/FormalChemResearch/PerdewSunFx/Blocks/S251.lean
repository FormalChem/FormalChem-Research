module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M100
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

theorem s_6_25 : under 2417851639633299851189166 dataR06 dataM100 = true := by decide +kernel
theorem s_7_25 : under 2417851639658762228973835 dataR07 dataM100 = true := by decide +kernel
theorem s_8_25 : under 2417851639690794695942555 dataR08 dataM100 = true := by decide +kernel
theorem s_9_25 : under 2417851639730926573542206 dataR09 dataM100 = true := by decide +kernel
theorem s_10_25 : under 2417851639781362959183228 dataR10 dataM100 = true := by decide +kernel
theorem s_11_25 : under 2417851639845150774573437 dataR11 dataM100 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
