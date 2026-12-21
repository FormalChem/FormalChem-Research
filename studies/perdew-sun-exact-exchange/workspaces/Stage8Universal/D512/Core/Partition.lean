import Stage8Universal.D512.Core.PartitionRow0
import Stage8Universal.D512.Core.PartitionRow1
import Stage8Universal.D512.Core.PartitionRow2
import Stage8Universal.D512.Core.PartitionRow3
import Stage8Universal.D512.Core.PartitionRow4
import Stage8Universal.D512.Core.PartitionRow5
import Stage8Universal.D512.Core.PartitionRow6
import Stage8Universal.D512.Core.PartitionRow7
import Stage8Universal.D512.Core.PartitionRow8
import Stage8Universal.D512.Core.PartitionRow9
import Stage8Universal.D512.Core.PartitionRow10
import Stage8Universal.D512.Core.PartitionRow11
import Stage8Universal.D512.Core.PartitionRow12
import Stage8Universal.D512.Core.PartitionRow13
import Stage8Universal.D512.Core.PartitionRow14
import Stage8Universal.D512.Core.PartitionRow15
import Stage8Universal.D512.Core.PartitionRow16
import Stage8Universal.D512.Core.PartitionRow17
import Stage8Universal.D512.Core.PartitionRow18
import Stage8Universal.D512.Core.PartitionRow19
import Stage8Universal.D512.Core.PartitionRow20
import Stage8Universal.D512.Core.PartitionRow21
import Stage8Universal.D512.Core.PartitionRow22
import Stage8Universal.D512.Core.PartitionRow23
import Stage8Universal.D512.Core.PartitionRow24
import Stage8Universal.D512.Core.PartitionRow25
import Stage8Universal.D512.Core.PartitionRow26
import Stage8Universal.D512.Core.PartitionRow27
import Stage8Universal.D512.Core.PartitionRow28
import Stage8Universal.D512.Core.PartitionRow29
import Stage8Universal.D512.Core.PartitionRow30
import Stage8Universal.D512.Core.PartitionRow31

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option linter.unusedSimpArgs false

theorem matched_append {a b : List Box} {c d : List Tree}
    (h : a.length = c.length) :
    matched (a ++ b) (c ++ d) = (matched a c && matched b d) := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simp [matched]
    | cons y ys => simp at h
  | cons x xs ih =>
    cases c with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [matched, ih h, Bool.and_assoc]

theorem matched_flatMap (l : List (List Box × List Tree))
    (h : l.all (fun p => (p.1.length = p.2.length && matched p.1 p.2)) = true) :
    matched (l.flatMap fun p => p.1) (l.flatMap fun p => p.2) = true := by
  induction l with
  | nil => simp [matched]
  | cons p ps ih =>
    obtain ⟨b, t⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at h
    simp only [List.flatMap_cons]
    have hlen : b.length = t.length := of_decide_eq_true h.1.1
    rw [matched_append hlen]
    simp [h.1.2, ih h.2]

theorem partition :
    contiguous 0 radialGrid = true ∧ contiguous 0 angleGrid = true ∧
    matched boxes trees = true := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have hb : boxes = (([(rowBoxes0, rowTrees0), (rowBoxes1, rowTrees1), (rowBoxes2, rowTrees2), (rowBoxes3, rowTrees3), (rowBoxes4, rowTrees4), (rowBoxes5, rowTrees5), (rowBoxes6, rowTrees6), (rowBoxes7, rowTrees7), (rowBoxes8, rowTrees8), (rowBoxes9, rowTrees9), (rowBoxes10, rowTrees10), (rowBoxes11, rowTrees11), (rowBoxes12, rowTrees12), (rowBoxes13, rowTrees13), (rowBoxes14, rowTrees14), (rowBoxes15, rowTrees15), (rowBoxes16, rowTrees16), (rowBoxes17, rowTrees17), (rowBoxes18, rowTrees18), (rowBoxes19, rowTrees19), (rowBoxes20, rowTrees20), (rowBoxes21, rowTrees21), (rowBoxes22, rowTrees22), (rowBoxes23, rowTrees23), (rowBoxes24, rowTrees24), (rowBoxes25, rowTrees25), (rowBoxes26, rowTrees26), (rowBoxes27, rowTrees27), (rowBoxes28, rowTrees28), (rowBoxes29, rowTrees29), (rowBoxes30, rowTrees30), (rowBoxes31, rowTrees31), (rowBoxes32, rowTrees32), (rowBoxes33, rowTrees33), (rowBoxes34, rowTrees34), (rowBoxes35, rowTrees35), (rowBoxes36, rowTrees36), (rowBoxes37, rowTrees37), (rowBoxes38, rowTrees38), (rowBoxes39, rowTrees39), (rowBoxes40, rowTrees40), (rowBoxes41, rowTrees41), (rowBoxes42, rowTrees42), (rowBoxes43, rowTrees43), (rowBoxes44, rowTrees44), (rowBoxes45, rowTrees45), (rowBoxes46, rowTrees46), (rowBoxes47, rowTrees47), (rowBoxes48, rowTrees48), (rowBoxes49, rowTrees49), (rowBoxes50, rowTrees50), (rowBoxes51, rowTrees51), (rowBoxes52, rowTrees52), (rowBoxes53, rowTrees53), (rowBoxes54, rowTrees54), (rowBoxes55, rowTrees55), (rowBoxes56, rowTrees56), (rowBoxes57, rowTrees57), (rowBoxes58, rowTrees58), (rowBoxes59, rowTrees59), (rowBoxes60, rowTrees60), (rowBoxes61, rowTrees61), (rowBoxes62, rowTrees62), (rowBoxes63, rowTrees63), (rowBoxes64, rowTrees64), (rowBoxes65, rowTrees65), (rowBoxes66, rowTrees66), (rowBoxes67, rowTrees67), (rowBoxes68, rowTrees68), (rowBoxes69, rowTrees69), (rowBoxes70, rowTrees70), (rowBoxes71, rowTrees71), (rowBoxes72, rowTrees72), (rowBoxes73, rowTrees73), (rowBoxes74, rowTrees74), (rowBoxes75, rowTrees75), (rowBoxes76, rowTrees76), (rowBoxes77, rowTrees77), (rowBoxes78, rowTrees78), (rowBoxes79, rowTrees79), (rowBoxes80, rowTrees80), (rowBoxes81, rowTrees81), (rowBoxes82, rowTrees82), (rowBoxes83, rowTrees83), (rowBoxes84, rowTrees84), (rowBoxes85, rowTrees85), (rowBoxes86, rowTrees86), (rowBoxes87, rowTrees87), (rowBoxes88, rowTrees88), (rowBoxes89, rowTrees89), (rowBoxes90, rowTrees90), (rowBoxes91, rowTrees91), (rowBoxes92, rowTrees92), (rowBoxes93, rowTrees93), (rowBoxes94, rowTrees94), (rowBoxes95, rowTrees95)]).flatMap fun p => p.1) := by
    simp [boxes, List.flatMap, List.append_assoc]
  have ht : trees = (([(rowBoxes0, rowTrees0), (rowBoxes1, rowTrees1), (rowBoxes2, rowTrees2), (rowBoxes3, rowTrees3), (rowBoxes4, rowTrees4), (rowBoxes5, rowTrees5), (rowBoxes6, rowTrees6), (rowBoxes7, rowTrees7), (rowBoxes8, rowTrees8), (rowBoxes9, rowTrees9), (rowBoxes10, rowTrees10), (rowBoxes11, rowTrees11), (rowBoxes12, rowTrees12), (rowBoxes13, rowTrees13), (rowBoxes14, rowTrees14), (rowBoxes15, rowTrees15), (rowBoxes16, rowTrees16), (rowBoxes17, rowTrees17), (rowBoxes18, rowTrees18), (rowBoxes19, rowTrees19), (rowBoxes20, rowTrees20), (rowBoxes21, rowTrees21), (rowBoxes22, rowTrees22), (rowBoxes23, rowTrees23), (rowBoxes24, rowTrees24), (rowBoxes25, rowTrees25), (rowBoxes26, rowTrees26), (rowBoxes27, rowTrees27), (rowBoxes28, rowTrees28), (rowBoxes29, rowTrees29), (rowBoxes30, rowTrees30), (rowBoxes31, rowTrees31), (rowBoxes32, rowTrees32), (rowBoxes33, rowTrees33), (rowBoxes34, rowTrees34), (rowBoxes35, rowTrees35), (rowBoxes36, rowTrees36), (rowBoxes37, rowTrees37), (rowBoxes38, rowTrees38), (rowBoxes39, rowTrees39), (rowBoxes40, rowTrees40), (rowBoxes41, rowTrees41), (rowBoxes42, rowTrees42), (rowBoxes43, rowTrees43), (rowBoxes44, rowTrees44), (rowBoxes45, rowTrees45), (rowBoxes46, rowTrees46), (rowBoxes47, rowTrees47), (rowBoxes48, rowTrees48), (rowBoxes49, rowTrees49), (rowBoxes50, rowTrees50), (rowBoxes51, rowTrees51), (rowBoxes52, rowTrees52), (rowBoxes53, rowTrees53), (rowBoxes54, rowTrees54), (rowBoxes55, rowTrees55), (rowBoxes56, rowTrees56), (rowBoxes57, rowTrees57), (rowBoxes58, rowTrees58), (rowBoxes59, rowTrees59), (rowBoxes60, rowTrees60), (rowBoxes61, rowTrees61), (rowBoxes62, rowTrees62), (rowBoxes63, rowTrees63), (rowBoxes64, rowTrees64), (rowBoxes65, rowTrees65), (rowBoxes66, rowTrees66), (rowBoxes67, rowTrees67), (rowBoxes68, rowTrees68), (rowBoxes69, rowTrees69), (rowBoxes70, rowTrees70), (rowBoxes71, rowTrees71), (rowBoxes72, rowTrees72), (rowBoxes73, rowTrees73), (rowBoxes74, rowTrees74), (rowBoxes75, rowTrees75), (rowBoxes76, rowTrees76), (rowBoxes77, rowTrees77), (rowBoxes78, rowTrees78), (rowBoxes79, rowTrees79), (rowBoxes80, rowTrees80), (rowBoxes81, rowTrees81), (rowBoxes82, rowTrees82), (rowBoxes83, rowTrees83), (rowBoxes84, rowTrees84), (rowBoxes85, rowTrees85), (rowBoxes86, rowTrees86), (rowBoxes87, rowTrees87), (rowBoxes88, rowTrees88), (rowBoxes89, rowTrees89), (rowBoxes90, rowTrees90), (rowBoxes91, rowTrees91), (rowBoxes92, rowTrees92), (rowBoxes93, rowTrees93), (rowBoxes94, rowTrees94), (rowBoxes95, rowTrees95)]).flatMap fun p => p.2) := by
    simp [trees, List.flatMap, List.append_assoc]
  rw [hb, ht]
  apply matched_flatMap
  simp [List.all_cons, List.all_nil,
    (lenRow0).1, (lenRow0).2, matchedRow0, (lenRow1).1, (lenRow1).2, matchedRow1, (lenRow2).1, (lenRow2).2, matchedRow2, (lenRow3).1, (lenRow3).2, matchedRow3, (lenRow4).1, (lenRow4).2, matchedRow4, (lenRow5).1, (lenRow5).2, matchedRow5, (lenRow6).1, (lenRow6).2, matchedRow6, (lenRow7).1, (lenRow7).2, matchedRow7, (lenRow8).1, (lenRow8).2, matchedRow8, (lenRow9).1, (lenRow9).2, matchedRow9, (lenRow10).1, (lenRow10).2, matchedRow10, (lenRow11).1, (lenRow11).2, matchedRow11, (lenRow12).1, (lenRow12).2, matchedRow12, (lenRow13).1, (lenRow13).2, matchedRow13, (lenRow14).1, (lenRow14).2, matchedRow14, (lenRow15).1, (lenRow15).2, matchedRow15, (lenRow16).1, (lenRow16).2, matchedRow16, (lenRow17).1, (lenRow17).2, matchedRow17, (lenRow18).1, (lenRow18).2, matchedRow18, (lenRow19).1, (lenRow19).2, matchedRow19, (lenRow20).1, (lenRow20).2, matchedRow20, (lenRow21).1, (lenRow21).2, matchedRow21, (lenRow22).1, (lenRow22).2, matchedRow22, (lenRow23).1, (lenRow23).2, matchedRow23, (lenRow24).1, (lenRow24).2, matchedRow24, (lenRow25).1, (lenRow25).2, matchedRow25, (lenRow26).1, (lenRow26).2, matchedRow26, (lenRow27).1, (lenRow27).2, matchedRow27, (lenRow28).1, (lenRow28).2, matchedRow28, (lenRow29).1, (lenRow29).2, matchedRow29, (lenRow30).1, (lenRow30).2, matchedRow30, (lenRow31).1, (lenRow31).2, matchedRow31, (lenRow32).1, (lenRow32).2, matchedRow32, (lenRow33).1, (lenRow33).2, matchedRow33, (lenRow34).1, (lenRow34).2, matchedRow34, (lenRow35).1, (lenRow35).2, matchedRow35, (lenRow36).1, (lenRow36).2, matchedRow36, (lenRow37).1, (lenRow37).2, matchedRow37, (lenRow38).1, (lenRow38).2, matchedRow38, (lenRow39).1, (lenRow39).2, matchedRow39, (lenRow40).1, (lenRow40).2, matchedRow40, (lenRow41).1, (lenRow41).2, matchedRow41, (lenRow42).1, (lenRow42).2, matchedRow42, (lenRow43).1, (lenRow43).2, matchedRow43, (lenRow44).1, (lenRow44).2, matchedRow44, (lenRow45).1, (lenRow45).2, matchedRow45, (lenRow46).1, (lenRow46).2, matchedRow46, (lenRow47).1, (lenRow47).2, matchedRow47, (lenRow48).1, (lenRow48).2, matchedRow48, (lenRow49).1, (lenRow49).2, matchedRow49, (lenRow50).1, (lenRow50).2, matchedRow50, (lenRow51).1, (lenRow51).2, matchedRow51, (lenRow52).1, (lenRow52).2, matchedRow52, (lenRow53).1, (lenRow53).2, matchedRow53, (lenRow54).1, (lenRow54).2, matchedRow54, (lenRow55).1, (lenRow55).2, matchedRow55, (lenRow56).1, (lenRow56).2, matchedRow56, (lenRow57).1, (lenRow57).2, matchedRow57, (lenRow58).1, (lenRow58).2, matchedRow58, (lenRow59).1, (lenRow59).2, matchedRow59, (lenRow60).1, (lenRow60).2, matchedRow60, (lenRow61).1, (lenRow61).2, matchedRow61, (lenRow62).1, (lenRow62).2, matchedRow62, (lenRow63).1, (lenRow63).2, matchedRow63, (lenRow64).1, (lenRow64).2, matchedRow64, (lenRow65).1, (lenRow65).2, matchedRow65, (lenRow66).1, (lenRow66).2, matchedRow66, (lenRow67).1, (lenRow67).2, matchedRow67, (lenRow68).1, (lenRow68).2, matchedRow68, (lenRow69).1, (lenRow69).2, matchedRow69, (lenRow70).1, (lenRow70).2, matchedRow70, (lenRow71).1, (lenRow71).2, matchedRow71, (lenRow72).1, (lenRow72).2, matchedRow72, (lenRow73).1, (lenRow73).2, matchedRow73, (lenRow74).1, (lenRow74).2, matchedRow74, (lenRow75).1, (lenRow75).2, matchedRow75, (lenRow76).1, (lenRow76).2, matchedRow76, (lenRow77).1, (lenRow77).2, matchedRow77, (lenRow78).1, (lenRow78).2, matchedRow78, (lenRow79).1, (lenRow79).2, matchedRow79, (lenRow80).1, (lenRow80).2, matchedRow80, (lenRow81).1, (lenRow81).2, matchedRow81, (lenRow82).1, (lenRow82).2, matchedRow82, (lenRow83).1, (lenRow83).2, matchedRow83, (lenRow84).1, (lenRow84).2, matchedRow84, (lenRow85).1, (lenRow85).2, matchedRow85, (lenRow86).1, (lenRow86).2, matchedRow86, (lenRow87).1, (lenRow87).2, matchedRow87, (lenRow88).1, (lenRow88).2, matchedRow88, (lenRow89).1, (lenRow89).2, matchedRow89, (lenRow90).1, (lenRow90).2, matchedRow90, (lenRow91).1, (lenRow91).2, matchedRow91, (lenRow92).1, (lenRow92).2, matchedRow92, (lenRow93).1, (lenRow93).2, matchedRow93, (lenRow94).1, (lenRow94).2, matchedRow94, (lenRow95).1, (lenRow95).2, matchedRow95]

theorem counts : boxes.length = 18624 ∧ trees.length = 18624 ∧
    (trees.map Tree.size).sum = 39315 := by
  have hb : boxes.length = 96*194 := by simp only [boxes, List.length_append, (lenRow0).1, (lenRow1).1, (lenRow2).1, (lenRow3).1, (lenRow4).1, (lenRow5).1, (lenRow6).1, (lenRow7).1, (lenRow8).1, (lenRow9).1, (lenRow10).1, (lenRow11).1, (lenRow12).1, (lenRow13).1, (lenRow14).1, (lenRow15).1, (lenRow16).1, (lenRow17).1, (lenRow18).1, (lenRow19).1, (lenRow20).1, (lenRow21).1, (lenRow22).1, (lenRow23).1, (lenRow24).1, (lenRow25).1, (lenRow26).1, (lenRow27).1, (lenRow28).1, (lenRow29).1, (lenRow30).1, (lenRow31).1, (lenRow32).1, (lenRow33).1, (lenRow34).1, (lenRow35).1, (lenRow36).1, (lenRow37).1, (lenRow38).1, (lenRow39).1, (lenRow40).1, (lenRow41).1, (lenRow42).1, (lenRow43).1, (lenRow44).1, (lenRow45).1, (lenRow46).1, (lenRow47).1, (lenRow48).1, (lenRow49).1, (lenRow50).1, (lenRow51).1, (lenRow52).1, (lenRow53).1, (lenRow54).1, (lenRow55).1, (lenRow56).1, (lenRow57).1, (lenRow58).1, (lenRow59).1, (lenRow60).1, (lenRow61).1, (lenRow62).1, (lenRow63).1, (lenRow64).1, (lenRow65).1, (lenRow66).1, (lenRow67).1, (lenRow68).1, (lenRow69).1, (lenRow70).1, (lenRow71).1, (lenRow72).1, (lenRow73).1, (lenRow74).1, (lenRow75).1, (lenRow76).1, (lenRow77).1, (lenRow78).1, (lenRow79).1, (lenRow80).1, (lenRow81).1, (lenRow82).1, (lenRow83).1, (lenRow84).1, (lenRow85).1, (lenRow86).1, (lenRow87).1, (lenRow88).1, (lenRow89).1, (lenRow90).1, (lenRow91).1, (lenRow92).1, (lenRow93).1, (lenRow94).1, (lenRow95).1]
  have ht : trees.length = 96*194 := by simp only [trees, List.length_append, (lenRow0).2, (lenRow1).2, (lenRow2).2, (lenRow3).2, (lenRow4).2, (lenRow5).2, (lenRow6).2, (lenRow7).2, (lenRow8).2, (lenRow9).2, (lenRow10).2, (lenRow11).2, (lenRow12).2, (lenRow13).2, (lenRow14).2, (lenRow15).2, (lenRow16).2, (lenRow17).2, (lenRow18).2, (lenRow19).2, (lenRow20).2, (lenRow21).2, (lenRow22).2, (lenRow23).2, (lenRow24).2, (lenRow25).2, (lenRow26).2, (lenRow27).2, (lenRow28).2, (lenRow29).2, (lenRow30).2, (lenRow31).2, (lenRow32).2, (lenRow33).2, (lenRow34).2, (lenRow35).2, (lenRow36).2, (lenRow37).2, (lenRow38).2, (lenRow39).2, (lenRow40).2, (lenRow41).2, (lenRow42).2, (lenRow43).2, (lenRow44).2, (lenRow45).2, (lenRow46).2, (lenRow47).2, (lenRow48).2, (lenRow49).2, (lenRow50).2, (lenRow51).2, (lenRow52).2, (lenRow53).2, (lenRow54).2, (lenRow55).2, (lenRow56).2, (lenRow57).2, (lenRow58).2, (lenRow59).2, (lenRow60).2, (lenRow61).2, (lenRow62).2, (lenRow63).2, (lenRow64).2, (lenRow65).2, (lenRow66).2, (lenRow67).2, (lenRow68).2, (lenRow69).2, (lenRow70).2, (lenRow71).2, (lenRow72).2, (lenRow73).2, (lenRow74).2, (lenRow75).2, (lenRow76).2, (lenRow77).2, (lenRow78).2, (lenRow79).2, (lenRow80).2, (lenRow81).2, (lenRow82).2, (lenRow83).2, (lenRow84).2, (lenRow85).2, (lenRow86).2, (lenRow87).2, (lenRow88).2, (lenRow89).2, (lenRow90).2, (lenRow91).2, (lenRow92).2, (lenRow93).2, (lenRow94).2, (lenRow95).2]
  have hs : (trees.map Tree.size).sum = 39315 := by
    simp only [trees, List.map_append, List.sum_append, sizeRow0, sizeRow1, sizeRow2, sizeRow3, sizeRow4, sizeRow5, sizeRow6, sizeRow7, sizeRow8, sizeRow9, sizeRow10, sizeRow11, sizeRow12, sizeRow13, sizeRow14, sizeRow15, sizeRow16, sizeRow17, sizeRow18, sizeRow19, sizeRow20, sizeRow21, sizeRow22, sizeRow23, sizeRow24, sizeRow25, sizeRow26, sizeRow27, sizeRow28, sizeRow29, sizeRow30, sizeRow31, sizeRow32, sizeRow33, sizeRow34, sizeRow35, sizeRow36, sizeRow37, sizeRow38, sizeRow39, sizeRow40, sizeRow41, sizeRow42, sizeRow43, sizeRow44, sizeRow45, sizeRow46, sizeRow47, sizeRow48, sizeRow49, sizeRow50, sizeRow51, sizeRow52, sizeRow53, sizeRow54, sizeRow55, sizeRow56, sizeRow57, sizeRow58, sizeRow59, sizeRow60, sizeRow61, sizeRow62, sizeRow63, sizeRow64, sizeRow65, sizeRow66, sizeRow67, sizeRow68, sizeRow69, sizeRow70, sizeRow71, sizeRow72, sizeRow73, sizeRow74, sizeRow75, sizeRow76, sizeRow77, sizeRow78, sizeRow79, sizeRow80, sizeRow81, sizeRow82, sizeRow83, sizeRow84, sizeRow85, sizeRow86, sizeRow87, sizeRow88, sizeRow89, sizeRow90, sizeRow91, sizeRow92, sizeRow93, sizeRow94, sizeRow95]
  refine ⟨?_, ?_, ?_⟩
  · rw [hb]
  · rw [ht]
  · rw [hs]
end Stage8Universal.D512
