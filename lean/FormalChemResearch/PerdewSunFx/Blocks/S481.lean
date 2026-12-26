module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M123
public import FormalChemResearch.PerdewSunFx.Blocks.R19
public import FormalChemResearch.PerdewSunFx.Blocks.R20
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_19_48 : under 2417851639322327740411371 dataR19 dataM123 = true := by decide +kernel
theorem s_20_48 : under 2417851639380714133289850 dataR20 dataM123 = true := by decide +kernel
theorem s_21_48 : under 2417851639504968719065423 dataR21 dataM123 = true := by decide +kernel
theorem s_22_48 : under 2417851639852563608067284 dataR22 dataM123 = true := by decide +kernel
theorem s_23_48 : under 2417851641766326848527644 dataR23 dataM123 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
