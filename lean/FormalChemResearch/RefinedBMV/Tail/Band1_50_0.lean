module

public import FormalChemResearch.RefinedBMV.Tail.Row1

public section
namespace FormalChemResearch.RefinedBMV.Sweep.Unit.Row1
open Newton Radix

set_option maxHeartbeats 150000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem band_50_0 :
    ((List.range 3).all fun a => (List.range 43).all fun b =>
      let f : Format := ⟨944,101,1⟩
      let xs := rates18.take (50+a)
      let ys := rates20.take (0+b)
      verify5 f xs ys && verify6 f xs ys && verify7 f xs ys) = true := by
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Unit.Row1
