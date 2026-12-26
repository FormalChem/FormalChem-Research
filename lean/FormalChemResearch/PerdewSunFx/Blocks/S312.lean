module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M106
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

theorem s_12_31 : under 2417851639312054703613349 dataR12 dataM106 = true := by decide +kernel
theorem s_13_31 : under 2417851639326911198585099 dataR13 dataM106 = true := by decide +kernel
theorem s_14_31 : under 2417851639346559527518117 dataR14 dataM106 = true := by decide +kernel
theorem s_15_31 : under 2417851639373185027499645 dataR15 dataM106 = true := by decide +kernel
theorem s_16_31 : under 2417851639410374365025304 dataR16 dataM106 = true := by decide +kernel
theorem s_17_31 : under 2417851639464587437045790 dataR17 dataM106 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
