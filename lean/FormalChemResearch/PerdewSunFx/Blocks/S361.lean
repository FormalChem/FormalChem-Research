module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M111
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

theorem s_6_36 : under 2417851639245009005446177 dataR06 dataM111 = true := by decide +kernel
theorem s_7_36 : under 2417851639247022573303630 dataR07 dataM111 = true := by decide +kernel
theorem s_8_36 : under 2417851639249555704593589 dataR08 dataM111 = true := by decide +kernel
theorem s_9_36 : under 2417851639252729338237597 dataR09 dataM111 = true := by decide +kernel
theorem s_10_36 : under 2417851639256717853600604 dataR10 dataM111 = true := by decide +kernel
theorem s_11_36 : under 2417851639261762201612916 dataR11 dataM111 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
