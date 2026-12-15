import SlicedFactors
import Phase4ATreeB
namespace RefinedBMV.AllNCubic.Interior.Phase4ASource
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem treeB0_packed : (treeB0.eval (fun j => (2:ℤ)^(44*([1,15,165,3135,31350][j.val]?.getD 0))) == _root_.Phase4A.bTiny0Part0) = true := by decide +kernel
theorem treeB1_packed : (treeB1.eval (fun j => (2:ℤ)^(44*([1,15,165,3135,31350][j.val]?.getD 0))) == _root_.Phase4A.bTiny1Part0) = true := by decide +kernel
theorem treeB2_packed : (treeB2.eval (fun j => (2:ℤ)^(44*([1,15,165,3135,31350][j.val]?.getD 0))) == _root_.Phase4A.bTiny2Part0) = true := by decide +kernel
end RefinedBMV.AllNCubic.Interior.Phase4ASource
