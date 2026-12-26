module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M110
public import FormalChemResearch.PerdewSunFx.Blocks.R00
public import FormalChemResearch.PerdewSunFx.Blocks.R01
public import FormalChemResearch.PerdewSunFx.Blocks.R02
public import FormalChemResearch.PerdewSunFx.Blocks.R03
public import FormalChemResearch.PerdewSunFx.Blocks.R04
public import FormalChemResearch.PerdewSunFx.Blocks.R05

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_0_35 : under 2417851639243038177098514 dataR00 dataM110 = true := by decide +kernel
theorem s_1_35 : under 2417851639243171547454176 dataR01 dataM110 = true := by decide +kernel
theorem s_2_35 : under 2417851639243575975300362 dataR02 dataM110 = true := by decide +kernel
theorem s_3_35 : under 2417851639244265473870026 dataR03 dataM110 = true := by decide +kernel
theorem s_4_35 : under 2417851639245265064981919 dataR04 dataM110 = true := by decide +kernel
theorem s_5_35 : under 2417851639246611260654126 dataR05 dataM110 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
