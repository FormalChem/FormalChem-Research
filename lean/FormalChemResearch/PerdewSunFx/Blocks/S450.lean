module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M120
public import FormalChemResearch.PerdewSunFx.Blocks.R11
public import FormalChemResearch.PerdewSunFx.Blocks.R12
public import FormalChemResearch.PerdewSunFx.Blocks.R13
public import FormalChemResearch.PerdewSunFx.Blocks.R14
public import FormalChemResearch.PerdewSunFx.Blocks.R15
public import FormalChemResearch.PerdewSunFx.Blocks.R16

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_11_45 : under 2417851639236986545652879 dataR11 dataM120 = true := by decide +kernel
theorem s_12_45 : under 2417851639240243208644988 dataR12 dataM120 = true := by decide +kernel
theorem s_13_45 : under 2417851639244472324124010 dataR13 dataM120 = true := by decide +kernel
theorem s_14_45 : under 2417851639250065504223728 dataR14 dataM120 = true := by decide +kernel
theorem s_15_45 : under 2417851639257644836651915 dataR15 dataM120 = true := by decide +kernel
theorem s_16_45 : under 2417851639268231317735335 dataR16 dataM120 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
