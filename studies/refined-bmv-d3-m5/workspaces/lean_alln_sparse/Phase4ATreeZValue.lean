import Phase4AFactorSound
import Phase4ATreeZ
namespace RefinedBMV.AllNCubic.Interior.Phase4ASource
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem treeZ_value (X Y U V b q e : ℝ) :
    (treeZ.map (fun (m,r,t) => t.eval ![e,q,b,V,U] * X^m * Y^r)).sum = z4 X Y U V b q e := by
  simp only [treeZ,treeZ0, treeZ1, treeZ2, treeZ3,Phase4AHorner.eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  norm_num [ua,ub,dua,dub,ddub,z4,p72] <;> ring
end
end RefinedBMV.AllNCubic.Interior.Phase4ASource
