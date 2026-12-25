module

public import FormalChemResearch.PerdewSunFx.Sub120.Tiling
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip12
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip13
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip14
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip15

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

set_option maxRecDepth 32768
set_option maxHeartbeats 0

@[expose] def tileCode12 : ℕ := 0x104021200821020849000821020848020105040105004020a41248000020a05020109004108104248004108104240105240020a0524

theorem certified12 : Certified wedge12 :=
  ⟨x12,y12,tileCode12,secants12,by decide +kernel⟩

@[expose] def tileCode13 : ℕ := 0x104021200821020849000821020848020105040105004020a41248000020a05030109004108104248004108104240105240030a0524

theorem certified13 : Certified wedge13 :=
  ⟨x13,y13,tileCode13,secants13,by decide +kernel⟩

@[expose] def tileCode14 : ℕ := 0x104204821020849000821020848020105040105004020a41248000020a05031024108106248004108104240104205240004140a0524

theorem certified14 : Certified wedge14 :=
  ⟨x14,y14,tileCode14,secants14,by decide +kernel⟩

@[expose] def tileCode15 : ℕ := 0x104204021020849000821020848020105040105004928020a41248000020a07004141030104208104204108248004108104240104205240004140a0524

theorem certified15 : Certified wedge15 :=
  ⟨x15,y15,tileCode15,secants15,by decide +kernel⟩

end FormalChemResearch.PerdewSunFx.Sub120
