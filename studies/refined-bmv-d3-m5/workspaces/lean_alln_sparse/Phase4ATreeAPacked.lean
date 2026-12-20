import SlicedFactors
import Phase4ATreeA
namespace RefinedBMV.AllNCubic.Interior.Phase4ASource
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem treeA0_packed : (treeA0.eval (fun j => (2:ℤ)^(44*([1,15,165,3135,31350][j.val]?.getD 0))) == _root_.Phase4A.aTiny0Part0) = true := by decide +kernel
theorem treeA1_packed : (treeA1.eval (fun j => (2:ℤ)^(44*([1,15,165,3135,31350][j.val]?.getD 0))) == _root_.Phase4A.aTiny1Part0) = true := by decide +kernel
theorem treeA2_packed : (treeA2.eval (fun j => (2:ℤ)^(44*([1,15,165,3135,31350][j.val]?.getD 0))) == _root_.Phase4A.aTiny2Part0) = true := by decide +kernel
end RefinedBMV.AllNCubic.Interior.Phase4ASource
