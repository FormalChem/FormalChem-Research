import Phase4AFactorSound
import Phase4ATreeB
namespace RefinedBMV.AllNCubic.Interior.Phase4ASource
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem treeB_value (X Y U V b q e : ℝ) :
    (treeB.map (fun (m,r,t) => t.eval ![e,q,b,V,U] * X^m * Y^r)).sum = ub X Y U V b q e := by
  simp only [treeB,treeB0, treeB1, treeB2,Phase4AHorner.eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  norm_num [ua,ub,dua,dub,ddub,z4,p72] <;> ring
end
end RefinedBMV.AllNCubic.Interior.Phase4ASource
