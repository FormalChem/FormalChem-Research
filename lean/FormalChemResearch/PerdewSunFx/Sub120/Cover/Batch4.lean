module

public import FormalChemResearch.PerdewSunFx.Sub120.Tiling
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip16
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip17
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip18
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip19

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

set_option maxRecDepth 32768
set_option maxHeartbeats 0

@[expose] def tileCode16 : ℕ := 0x104204021120849000821020848020105040105004128124a41248000020a07004141004140104208101104204108248004108188186240104205240004140a0524

theorem certified16 : Certified wedge16 :=
  ⟨x16,y16,tileCode16,secants16,by decide +kernel⟩

@[expose] def tileCode17 : ℕ := 0x104204120849000821020848020105040105004108104a41248000020a07004141004140101104204108248004108104208104206240104205240004140a0524

theorem certified17 : Certified wedge17 :=
  ⟨x17,y17,tileCode17,secants17,by decide +kernel⟩

@[expose] def tileCode18 : ℕ := 0x104204120849000821020848020940905040105004108104241248000124a00829004141004140101104206108248004108104208104204108240104205240004140a0524

theorem certified18 : Certified wedge18 :=
  ⟨x18,y18,tileCode18,secants18,by decide +kernel⟩

@[expose] def tileCode19 : ℕ := 0x104204100849000821020848020840925040105004108104241248000104a04929004141004140105004108108248004108104208104204108240104205240004140a0524

theorem certified19 : Certified wedge19 :=
  ⟨x19,y19,tileCode19,secants19,by decide +kernel⟩

end FormalChemResearch.PerdewSunFx.Sub120
