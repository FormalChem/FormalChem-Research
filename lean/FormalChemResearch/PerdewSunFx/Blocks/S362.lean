module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M111
public import FormalChemResearch.PerdewSunFx.Blocks.R12
public import FormalChemResearch.PerdewSunFx.Blocks.R13
public import FormalChemResearch.PerdewSunFx.Blocks.R14
public import FormalChemResearch.PerdewSunFx.Blocks.R15
public import FormalChemResearch.PerdewSunFx.Blocks.R16
public import FormalChemResearch.PerdewSunFx.Blocks.R17

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_12_36 : under 2417851639268205465856206 dataR12 dataM111 = true := by decide +kernel
theorem s_13_36 : under 2417851639276572714359583 dataR13 dataM111 = true := by decide +kernel
theorem s_14_36 : under 2417851639287638746500494 dataR14 dataM111 = true := by decide +kernel
theorem s_15_36 : under 2417851639302634354501959 dataR15 dataM111 = true := by decide +kernel
theorem s_16_36 : under 2417851639323579565962998 dataR16 dataM111 = true := by decide +kernel
theorem s_17_36 : under 2417851639354112625516376 dataR17 dataM111 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
