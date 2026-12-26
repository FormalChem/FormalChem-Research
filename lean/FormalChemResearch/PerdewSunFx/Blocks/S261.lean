module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M101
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

theorem s_6_26 : under 2417851639422285428230727 dataR06 dataM101 = true := by decide +kernel
theorem s_7_26 : under 2417851639435004685362150 dataR07 dataM101 = true := by decide +kernel
theorem s_8_26 : under 2417851639451005908318408 dataR08 dataM101 = true := by decide +kernel
theorem s_9_26 : under 2417851639471053041177466 dataR09 dataM101 = true := by decide +kernel
theorem s_10_26 : under 2417851639496247599328042 dataR10 dataM101 = true := by decide +kernel
theorem s_11_26 : under 2417851639528111615825682 dataR11 dataM101 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
