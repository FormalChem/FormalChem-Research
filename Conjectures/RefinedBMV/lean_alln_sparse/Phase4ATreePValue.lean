import Phase4AFactorSound
import Phase4ATreeP
namespace RefinedBMV.AllNCubic.Interior.Phase4ASource
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem treeP_value (X Y U V b q e : ℝ) :
    (treeP.map (fun (m,r,t) => t.eval ![e,q,b,V,U] * X^m * Y^r)).sum = p72 X Y U V b q e := by
  simp only [treeP,treeP0, treeP1, treeP2, treeP3, treeP4, treeP5, treeP6, treeP7, treeP8, treeP9, treeP10, treeP11, treeP12, treeP13, treeP14, treeP15, treeP16, treeP17,Phase4AHorner.eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  norm_num [ua,ub,dua,dub,ddub,z4,p72] <;> ring
end
end RefinedBMV.AllNCubic.Interior.Phase4ASource
