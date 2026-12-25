module

public import FormalChemResearch.PerdewSunFx.Sub120.Tiling
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip20
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip21
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip22
public import FormalChemResearch.PerdewSunFx.Sub120.Axes.Strip23

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

set_option maxRecDepth 32768
set_option maxHeartbeats 0

@[expose] def tileCode20 : ℕ := 0x104204109000808821020821048020840821040924109004108104241248000104204109006141004140105048004044108104208104204108240104205240004140a0524

theorem certified20 : Certified wedge20 :=
  ⟨x20,y20,tileCode20,secants20,by decide +kernel⟩

@[expose] def tileCode21 : ℕ := 0x104204109000828821020821048020840821040824109004044108104241248000104204109004108141004140180829048004140108104204108208104204204108240104204204109240004140a0524

theorem certified21 : Certified wedge21 :=
  ⟨x21,y21,tileCode21,secants21,by decide +kernel⟩

@[expose] def tileCode22 : ℕ := 0x1042041090008280210208210480208408210408210041441081042412480001042041090041081c1004140180829048004140004108208104204204108240104204204109240004140a0524

theorem certified22 : Certified wedge22 :=
  ⟨x22,y22,tileCode22,secants22,by decide +kernel⟩

@[expose] def tileCode23 : ℕ := 0x1042041090008280210202208210480208408210408210041401081008091042412480001042041090041081c1006020a40020a00925029048004140000108208101104204204108240104204204109240006140a0524

theorem certified23 : Certified wedge23 :=
  ⟨x23,y23,tileCode23,secants23,by decide +kernel⟩

end FormalChemResearch.PerdewSunFx.Sub120
