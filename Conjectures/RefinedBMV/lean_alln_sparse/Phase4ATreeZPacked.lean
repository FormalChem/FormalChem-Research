import SlicedFactors
import Phase4ATreeZ
namespace RefinedBMV.AllNCubic.Interior.Phase4ASource
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem treeZ0_packed : (treeZ0.eval (fun j => (2:ℤ)^(44*([1,15,165,3135,31350][j.val]?.getD 0))) == _root_.Phase4A.zTiny0Part0) = true := by decide +kernel
theorem treeZ1_packed : (treeZ1.eval (fun j => (2:ℤ)^(44*([1,15,165,3135,31350][j.val]?.getD 0))) == _root_.Phase4A.zTiny1Part0) = true := by decide +kernel
theorem treeZ2_packed : (treeZ2.eval (fun j => (2:ℤ)^(44*([1,15,165,3135,31350][j.val]?.getD 0))) == _root_.Phase4A.zTiny2Part0) = true := by decide +kernel
theorem treeZ3_packed : (treeZ3.eval (fun j => (2:ℤ)^(44*([1,15,165,3135,31350][j.val]?.getD 0))) == _root_.Phase4A.zTiny3Part0) = true := by decide +kernel
end RefinedBMV.AllNCubic.Interior.Phase4ASource
