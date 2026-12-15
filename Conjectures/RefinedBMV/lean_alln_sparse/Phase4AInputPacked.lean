import Phase4AFormalSource
import Phase4ATreeAPacked
import Phase4ATreeBPacked
import Phase4ATreeZPacked
import Phase4ATreePPacked
namespace RefinedBMV.AllNCubic.Interior.Phase4AKronecker
open Phase4ASource
noncomputable section
theorem packedTreeA : (treeGroups treeA).map packGroup = _root_.Phase4A.aTiny := by
  simp only [treeGroups,treeA,packGroup,List.map_cons,List.map_nil,pack_horner,_root_.Phase4A.aTiny]
  unfold packedCoords
  rw [eq_of_beq treeA0_packed, eq_of_beq treeA1_packed, eq_of_beq treeA2_packed]
theorem packedTreeB : (treeGroups treeB).map packGroup = _root_.Phase4A.bTiny := by
  simp only [treeGroups,treeB,packGroup,List.map_cons,List.map_nil,pack_horner,_root_.Phase4A.bTiny]
  unfold packedCoords
  rw [eq_of_beq treeB0_packed, eq_of_beq treeB1_packed, eq_of_beq treeB2_packed]
theorem packedTreeZ : (treeGroups treeZ).map packGroup = _root_.Phase4A.zTiny := by
  simp only [treeGroups,treeZ,packGroup,List.map_cons,List.map_nil,pack_horner,_root_.Phase4A.zTiny]
  unfold packedCoords
  rw [eq_of_beq treeZ0_packed, eq_of_beq treeZ1_packed, eq_of_beq treeZ2_packed, eq_of_beq treeZ3_packed]
theorem packedTreeP : (treeGroups treeP).map packGroup = _root_.Phase4A.pTiny := by
  simp only [treeGroups,treeP,packGroup,List.map_cons,List.map_nil,pack_horner,_root_.Phase4A.pTiny]
  unfold packedCoords
  rw [eq_of_beq treeP0_packed, eq_of_beq treeP1_packed, eq_of_beq treeP2_packed, eq_of_beq treeP3_packed, eq_of_beq treeP4_packed, eq_of_beq treeP5_packed, eq_of_beq treeP6_packed, eq_of_beq treeP7_packed, eq_of_beq treeP8_packed, eq_of_beq treeP9_packed, eq_of_beq treeP10_packed, eq_of_beq treeP11_packed, eq_of_beq treeP12_packed, eq_of_beq treeP13_packed, eq_of_beq treeP14_packed, eq_of_beq treeP15_packed, eq_of_beq treeP16_packed, eq_of_beq treeP17_packed]
end
end RefinedBMV.AllNCubic.Interior.Phase4AKronecker
