module

public import FormalChemResearch.PerdewSunFx.Sub120.Wedge
public import FormalChemResearch.PerdewSunFx.Sub120.CornerData

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

set_option maxRecDepth 8192
set_option maxHeartbeats 0

@[expose] def wedge0 : Wedge := ⟨0,1,3,100,
  [],
  []⟩

theorem split0 : wedge0.check scattered = true := by decide +kernel

@[expose] def wedge1 : Wedge := ⟨3,100,1,30,
  [(3,57764952)],
  [(100,-57764952)]⟩

theorem split1 : wedge1.check scattered = true := by decide +kernel

@[expose] def wedge2 : Wedge := ⟨1,30,1,27,
  [(3,137345040)],
  [(90,-79580088), (100,-57764952)]⟩

theorem split2 : wedge2.check scattered = true := by decide +kernel

@[expose] def wedge3 : Wedge := ⟨1,27,1,24,
  [(3,305393544)],
  [(81,-168048504), (90,-79580088), (100,-57764952)]⟩

theorem split3 : wedge3.check scattered = true := by decide +kernel

@[expose] def wedge4 : Wedge := ⟨1,24,3,64,
  [(3,625599744)],
  [(72,-320206200), (81,-168048504), (90,-79580088), (100,-57764952)]⟩

theorem split4 : wedge4.check scattered = true := by decide +kernel

@[expose] def wedge5 : Wedge := ⟨3,64,1,20,
  [(3,685778604)],
  [(64,-60178860), (72,-320206200), (81,-168048504), (90,-79580088), (100,-57764952)]⟩

theorem split5 : wedge5.check scattered = true := by decide +kernel

@[expose] def wedge6 : Wedge := ⟨1,20,1,18,
  [(3,1104553092), (5,-109300800)],
  [(60,-418774488), (64,-60178860), (72,-320206200), (81,-168048504), (90,-79580088), (100,51535848)]⟩

theorem split6 : wedge6.check scattered = true := by decide +kernel

@[expose] def wedge7 : Wedge := ⟨1,18,3,50,
  [(3,1383537420), (5,-301256983)],
  [(54,-278984328), (60,-418774488), (64,-60178860), (72,-320206200), (81,-168048504), (90,112376095),
    (100,51535848)]⟩

theorem split7 : wedge7.check scattered = true := by decide +kernel

@[expose] def wedge8 : Wedge := ⟨3,50,3,49,
  [(3,1383537420), (5,-301256983), (6,-100245360)],
  [(54,-278984328), (60,-418774488), (64,-60178860), (72,-320206200), (81,-168048504), (90,112376095),
    (100,151781208)]⟩

theorem split8 : wedge8.check scattered = true := by decide +kernel

@[expose] def wedge9 : Wedge := ⟨3,49,5,81,
  [(3,1532038452), (5,-301256983), (6,-100245360)],
  [(49,-148501032), (54,-278984328), (60,-418774488), (64,-60178860), (72,-320206200), (81,-168048504),
    (90,112376095), (100,151781208)]⟩

theorem split9 : wedge9.check scattered = true := by decide +kernel

@[expose] def wedge10 : Wedge := ⟨5,81,1,15,
  [(3,1532038452), (5,-646500682), (6,-100245360)],
  [(49,-148501032), (54,-278984328), (60,-418774488), (64,-60178860), (72,-320206200), (81,177195195),
    (90,112376095), (100,151781208)]⟩

theorem split10 : wedge10.check scattered = true := by decide +kernel

@[expose] def wedge11 : Wedge := ⟨1,15,5,72,
  [(3,1882396188), (5,-646500682), (6,-244337536)],
  [(45,-350357736), (49,-148501032), (54,-278984328), (60,-418774488), (64,-60178860), (72,-320206200),
    (81,177195195), (90,256468271), (100,151781208)]⟩

theorem split11 : wedge11.check scattered = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.Sub120
