module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M112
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

theorem s_6_37 : under 2417851639242150530650520 dataR06 dataM112 = true := by decide +kernel
theorem s_7_37 : under 2417851639243991475761647 dataR07 dataM112 = true := by decide +kernel
theorem s_8_37 : under 2417851639246307442242158 dataR08 dataM112 = true := by decide +kernel
theorem s_9_37 : under 2417851639249209000945442 dataR09 dataM112 = true := by decide +kernel
theorem s_10_37 : under 2417851639252855581730394 dataR10 dataM112 = true := by decide +kernel
theorem s_11_37 : under 2417851639257467478855053 dataR11 dataM112 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
