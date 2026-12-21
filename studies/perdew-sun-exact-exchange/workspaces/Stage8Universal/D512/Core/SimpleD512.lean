import Stage8Universal.D512.Core.GridValues
import Stage8Universal.D512.Core.Partition
import Stage8Universal.D512.Core.BoxIndex
import Stage8Universal.D512.Core.SimpleRow
import Stage8Universal.D512.Core.SimpleD512_0
import Stage8Universal.D512.Core.SimpleD512_1
import Stage8Universal.D512.Core.SimpleD512_2
import Stage8Universal.D512.Core.SimpleD512_3
import Stage8Universal.D512.Core.SimpleD512_4
import Stage8Universal.D512.Core.SimpleD512_5
import Stage8Universal.D512.Core.SimpleD512_6
import Stage8Universal.D512.Core.SimpleD512_7
import Stage8Universal.D512.Core.SimpleD512_8
import Stage8Universal.D512.Core.SimpleD512_9
import Stage8Universal.D512.Core.SimpleD512_10
import Stage8Universal.D512.Core.SimpleD512_11
import Stage8Universal.D512.Core.SimpleD512_12
import Stage8Universal.D512.Core.SimpleD512_13
import Stage8Universal.D512.Core.SimpleD512_14
import Stage8Universal.D512.Core.SimpleD512_15
import Stage8Universal.D512.Core.SimpleD512_16
import Stage8Universal.D512.Core.SimpleD512_17
import Stage8Universal.D512.Core.SimpleD512_18
import Stage8Universal.D512.Core.SimpleD512_19
import Stage8Universal.D512.Core.SimpleD512_20
import Stage8Universal.D512.Core.SimpleD512_21
import Stage8Universal.D512.Core.SimpleD512_22
import Stage8Universal.D512.Core.SimpleD512_23
import Stage8Universal.D512.Core.SimpleD512_24
import Stage8Universal.D512.Core.SimpleD512_25
import Stage8Universal.D512.Core.SimpleD512_26
import Stage8Universal.D512.Core.SimpleD512_27
import Stage8Universal.D512.Core.SimpleD512_28
import Stage8Universal.D512.Core.SimpleD512_29
import Stage8Universal.D512.Core.SimpleD512_30
import Stage8Universal.D512.Core.SimpleD512_31
import Stage8Universal.D512.Core.SimpleD512_32
import Stage8Universal.D512.Core.SimpleD512_33
import Stage8Universal.D512.Core.SimpleD512_34
import Stage8Universal.D512.Core.SimpleD512_35
import Stage8Universal.D512.Core.SimpleD512_36
import Stage8Universal.D512.Core.SimpleD512_37
import Stage8Universal.D512.Core.SimpleD512_38
import Stage8Universal.D512.Core.SimpleD512_39
import Stage8Universal.D512.Core.SimpleD512_40
import Stage8Universal.D512.Core.SimpleD512_41
import Stage8Universal.D512.Core.SimpleD512_42
import Stage8Universal.D512.Core.SimpleD512_43
import Stage8Universal.D512.Core.SimpleD512_44
import Stage8Universal.D512.Core.SimpleD512_45
import Stage8Universal.D512.Core.SimpleD512_46
import Stage8Universal.D512.Core.SimpleD512_47
import Stage8Universal.D512.Core.SimpleD512_48
import Stage8Universal.D512.Core.SimpleD512_49
import Stage8Universal.D512.Core.SimpleD512_50
import Stage8Universal.D512.Core.SimpleD512_51
import Stage8Universal.D512.Core.SimpleD512_52
import Stage8Universal.D512.Core.SimpleD512_53
import Stage8Universal.D512.Core.SimpleD512_54
import Stage8Universal.D512.Core.SimpleD512_55
import Stage8Universal.D512.Core.SimpleD512_56
import Stage8Universal.D512.Core.SimpleD512_57
import Stage8Universal.D512.Core.SimpleD512_58
import Stage8Universal.D512.Core.SimpleD512_59
import Stage8Universal.D512.Core.SimpleD512_60
import Stage8Universal.D512.Core.SimpleD512_61
import Stage8Universal.D512.Core.SimpleD512_62
import Stage8Universal.D512.Core.SimpleD512_63
import Stage8Universal.D512.Core.SimpleD512_64
import Stage8Universal.D512.Core.SimpleD512_65
import Stage8Universal.D512.Core.SimpleD512_66
import Stage8Universal.D512.Core.SimpleD512_67
import Stage8Universal.D512.Core.SimpleD512_68
import Stage8Universal.D512.Core.SimpleD512_69
import Stage8Universal.D512.Core.SimpleD512_70
import Stage8Universal.D512.Core.SimpleD512_71
import Stage8Universal.D512.Core.SimpleD512_72
import Stage8Universal.D512.Core.SimpleD512_73
import Stage8Universal.D512.Core.SimpleD512_74
import Stage8Universal.D512.Core.SimpleD512_75
import Stage8Universal.D512.Core.SimpleD512_76
import Stage8Universal.D512.Core.SimpleD512_77
import Stage8Universal.D512.Core.SimpleD512_78
import Stage8Universal.D512.Core.SimpleD512_79
import Stage8Universal.D512.Core.SimpleD512_80
import Stage8Universal.D512.Core.SimpleD512_81
import Stage8Universal.D512.Core.SimpleD512_82
import Stage8Universal.D512.Core.SimpleD512_83
import Stage8Universal.D512.Core.SimpleD512_84
import Stage8Universal.D512.Core.SimpleD512_85
import Stage8Universal.D512.Core.SimpleD512_86
import Stage8Universal.D512.Core.SimpleD512_87
import Stage8Universal.D512.Core.SimpleD512_88
import Stage8Universal.D512.Core.SimpleD512_89
import Stage8Universal.D512.Core.SimpleD512_90
import Stage8Universal.D512.Core.SimpleD512_91
import Stage8Universal.D512.Core.SimpleD512_92
import Stage8Universal.D512.Core.SimpleD512_93
import Stage8Universal.D512.Core.SimpleD512_94
import Stage8Universal.D512.Core.SimpleD512_95

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false

def rowBoxesList : List (List Box) := [rowBoxes0, rowBoxes1, rowBoxes2, rowBoxes3, rowBoxes4, rowBoxes5, rowBoxes6, rowBoxes7, rowBoxes8, rowBoxes9, rowBoxes10, rowBoxes11, rowBoxes12, rowBoxes13, rowBoxes14, rowBoxes15, rowBoxes16, rowBoxes17, rowBoxes18, rowBoxes19, rowBoxes20, rowBoxes21, rowBoxes22, rowBoxes23, rowBoxes24, rowBoxes25, rowBoxes26, rowBoxes27, rowBoxes28, rowBoxes29, rowBoxes30, rowBoxes31, rowBoxes32, rowBoxes33, rowBoxes34, rowBoxes35, rowBoxes36, rowBoxes37, rowBoxes38, rowBoxes39, rowBoxes40, rowBoxes41, rowBoxes42, rowBoxes43, rowBoxes44, rowBoxes45, rowBoxes46, rowBoxes47, rowBoxes48, rowBoxes49, rowBoxes50, rowBoxes51, rowBoxes52, rowBoxes53, rowBoxes54, rowBoxes55, rowBoxes56, rowBoxes57, rowBoxes58, rowBoxes59, rowBoxes60, rowBoxes61, rowBoxes62, rowBoxes63, rowBoxes64, rowBoxes65, rowBoxes66, rowBoxes67, rowBoxes68, rowBoxes69, rowBoxes70, rowBoxes71, rowBoxes72, rowBoxes73, rowBoxes74, rowBoxes75, rowBoxes76, rowBoxes77, rowBoxes78, rowBoxes79, rowBoxes80, rowBoxes81, rowBoxes82, rowBoxes83, rowBoxes84, rowBoxes85, rowBoxes86, rowBoxes87, rowBoxes88, rowBoxes89, rowBoxes90, rowBoxes91, rowBoxes92, rowBoxes93, rowBoxes94, rowBoxes95]
def rowTreesList : List (List Tree) := [rowTrees0, rowTrees1, rowTrees2, rowTrees3, rowTrees4, rowTrees5, rowTrees6, rowTrees7, rowTrees8, rowTrees9, rowTrees10, rowTrees11, rowTrees12, rowTrees13, rowTrees14, rowTrees15, rowTrees16, rowTrees17, rowTrees18, rowTrees19, rowTrees20, rowTrees21, rowTrees22, rowTrees23, rowTrees24, rowTrees25, rowTrees26, rowTrees27, rowTrees28, rowTrees29, rowTrees30, rowTrees31, rowTrees32, rowTrees33, rowTrees34, rowTrees35, rowTrees36, rowTrees37, rowTrees38, rowTrees39, rowTrees40, rowTrees41, rowTrees42, rowTrees43, rowTrees44, rowTrees45, rowTrees46, rowTrees47, rowTrees48, rowTrees49, rowTrees50, rowTrees51, rowTrees52, rowTrees53, rowTrees54, rowTrees55, rowTrees56, rowTrees57, rowTrees58, rowTrees59, rowTrees60, rowTrees61, rowTrees62, rowTrees63, rowTrees64, rowTrees65, rowTrees66, rowTrees67, rowTrees68, rowTrees69, rowTrees70, rowTrees71, rowTrees72, rowTrees73, rowTrees74, rowTrees75, rowTrees76, rowTrees77, rowTrees78, rowTrees79, rowTrees80, rowTrees81, rowTrees82, rowTrees83, rowTrees84, rowTrees85, rowTrees86, rowTrees87, rowTrees88, rowTrees89, rowTrees90, rowTrees91, rowTrees92, rowTrees93, rowTrees94, rowTrees95]
def rowGList : List (List (List Nat)) := [Basis.g0, Basis.g1, Basis.g2, Basis.g3, Basis.g4, Basis.g5, Basis.g6, Basis.g7, Basis.g8, Basis.g9, Basis.g10, Basis.g11, Basis.g12, Basis.g13, Basis.g14, Basis.g15, Basis.g16, Basis.g17, Basis.g18, Basis.g19, Basis.g20, Basis.g21, Basis.g22, Basis.g23, Basis.g24, Basis.g25, Basis.g26, Basis.g27, Basis.g28, Basis.g29, Basis.g30, Basis.g31, Basis.g32, Basis.g33, Basis.g34, Basis.g35, Basis.g36, Basis.g37, Basis.g38, Basis.g39, Basis.g40, Basis.g41, Basis.g42, Basis.g43, Basis.g44, Basis.g45, Basis.g46, Basis.g47, Basis.g48, Basis.g49, Basis.g50, Basis.g51, Basis.g52, Basis.g53, Basis.g54, Basis.g55, Basis.g56, Basis.g57, Basis.g58, Basis.g59, Basis.g60, Basis.g61, Basis.g62, Basis.g63, Basis.g64, Basis.g65, Basis.g66, Basis.g67, Basis.g68, Basis.g69, Basis.g70, Basis.g71, Basis.g72, Basis.g73, Basis.g74, Basis.g75, Basis.g76, Basis.g77, Basis.g78, Basis.g79, Basis.g80, Basis.g81, Basis.g82, Basis.g83, Basis.g84, Basis.g85, Basis.g86, Basis.g87, Basis.g88, Basis.g89, Basis.g90, Basis.g91, Basis.g92, Basis.g93, Basis.g94, Basis.g95]

theorem gridValues_eq_rowGList : Basis.gridValues = rowGList := rfl

theorem rowTreesList_all : rowTreesList.all (fun l => decide (l.length = 194)) = true := by
  decide +kernel

theorem rowBoxesList_all : rowBoxesList.all (fun l => decide (l.length = 194)) = true := by
  decide +kernel

theorem rowTreesList_len : ∀ l ∈ rowTreesList, l.length = 194 :=
  fun l hl => of_decide_eq_true (List.all_eq_true.mp rowTreesList_all l hl)

theorem rowBoxesList_len : ∀ l ∈ rowBoxesList, l.length = 194 :=
  fun l hl => of_decide_eq_true (List.all_eq_true.mp rowBoxesList_all l hl)

theorem rowTreesList_length : rowTreesList.length = 96 := rfl
theorem rowBoxesList_length : rowBoxesList.length = 96 := rfl
theorem rowGList_length : rowGList.length = 96 := rfl

theorem flatten_get? {α : Type} (ls : List (List α)) (hlen : ∀ l ∈ ls, l.length = 194) :
    ∀ (i : Nat) (hi : i < ls.length) (j : Nat) (_hj : j < 194),
      ls.flatten[194 * i + j]? = (ls[i]'hi)[j]? := by
  induction ls with
  | nil => intro i hi j _; simp at hi
  | cons l ls ih =>
    intro i hi j hj
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add]
      rw [List.flatten_cons]
      have hl : l.length = 194 := hlen l (by simp)
      rw [List.getElem?_append_left (by omega)]
      rfl
    | succ i =>
      rw [List.flatten_cons]
      have hl : l.length = 194 := hlen l (by simp)
      have hli : i < ls.length := by simp at hi; omega
      have hmem : ∀ x ∈ ls, x.length = 194 := fun x hx => hlen x (by simp [hx])
      have hstep : 194 * (i + 1) + j = l.length + (194 * i + j) := by omega
      rw [hstep, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      have hrec := ih hmem i hli j hj
      simpa using hrec

theorem trees_eq : trees = rowTreesList.flatten := by
  simp [trees, rowTreesList, List.flatten, List.append_assoc]

theorem boxes_eq : boxes = rowBoxesList.flatten := by
  simp [boxes, rowBoxesList, List.flatten, List.append_assoc]

theorem trees_get? (i : Nat) (hi : i < 96) (j : Nat) (hj : j < 194) :
    trees[194 * i + j]? = (rowTreesList[i]'hi)[j]? := by
  rw [trees_eq]
  exact flatten_get? rowTreesList rowTreesList_len i hi j hj

theorem treeAt_row (i : Nat) (hi : i < 96) (j : Nat) (hj : j < 194) :
    treeAt i j = (rowTreesList[i]'hi)[j]?.getD (.leaf .simple) := by
  unfold treeAt
  rw [trees_get? i hi j hj]

theorem rowBoxes_get? (i : Nat) (hi : i < 96) (j : Nat) (hj : j < 194) :
    (rowBoxesList[i]'hi)[j]? = some (boxAt i j) := by
  have hflat := flatten_get? rowBoxesList rowBoxesList_len i hi j hj
  rw [← hflat, ← boxes_eq]
  rw [indexed_boxes]
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some]
  have hdiv : (194 * i + j) / 194 = i := by
    rw [show 194 * i + j = j + 194 * i by omega,
      Nat.add_mul_div_left j i (by decide : 0 < 194),
      Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : (194 * i + j) % 194 = j := by
    rw [show 194 * i + j = j + 194 * i by omega,
      Nat.add_mul_mod_self_left j 194 i, Nat.mod_eq_of_lt (by omega)]
  rw [hdiv, hmod]

theorem cachedGrid_row (i j : Nat) :
    cachedGrid i j = ((rowGList[i]?.getD [])[j]?).getD [] := by
  unfold cachedGrid
  rw [gridValues_eq_rowGList]

theorem isSimpleRow_eq (t : Tree) : isSimple t = isSimpleRow t := by
  cases t with
  | leaf m => cases m <;> rfl
  | fork _ _ _ => rfl

theorem simpleCheck_eq_row (i j : Nat)
    (hiT : i < rowTreesList.length) (hiB : i < rowBoxesList.length)
    (hiG : i < rowGList.length) (hj : j < 194) :
    simpleCheck i j =
      (isSimpleRow ((rowTreesList[i]'hiT)[j]?.getD (.leaf .simple)) &&
       Simple.test ((rowBoxesList[i]'hiB)[j]?.getD ⟨0,0,0,0,false⟩)
                   ((rowGList[i]'hiG)[j]?.getD [])) := by
  unfold simpleCheck
  rw [isSimpleRow_eq, treeAt_row i hiT j hj]
  have hb := rowBoxes_get? i hiB j hj
  have hbd : ((rowBoxesList[i]'hiB)[j]?.getD ⟨0,0,0,0,false⟩) = boxAt i j := by
    rw [hb]; rfl
  rw [← hbd]
  rw [cachedGrid_row i j]
  have hget : rowGList[i]? = some (rowGList[i]'hiG) := List.getElem?_eq_getElem hiG
  rw [hget, Option.getD_some]

def simpleRows := [simple0, simple1, simple2, simple3, simple4, simple5, simple6, simple7, simple8, simple9, simple10, simple11, simple12, simple13, simple14, simple15, simple16, simple17, simple18, simple19, simple20, simple21, simple22, simple23, simple24, simple25, simple26, simple27, simple28, simple29, simple30, simple31, simple32, simple33, simple34, simple35, simple36, simple37, simple38, simple39, simple40, simple41, simple42, simple43, simple44, simple45, simple46, simple47, simple48, simple49, simple50, simple51, simple52, simple53, simple54, simple55, simple56, simple57, simple58, simple59, simple60, simple61, simple62, simple63, simple64, simple65, simple66, simple67, simple68, simple69, simple70, simple71, simple72, simple73, simple74, simple75, simple76, simple77, simple78, simple79, simple80, simple81, simple82, simple83, simple84, simple85, simple86, simple87, simple88, simple89, simple90, simple91, simple92, simple93, simple94, simple95]

theorem simple0_eq : simple0.all (simpleCheck 0) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes0 rowTrees0 Basis.g0 0 true simple0 simple0_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow0.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 0 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[0]'(by rw [rowTreesList_length]; decide)) = rowTrees0 := rfl
  have hB : (rowBoxesList[0]'(by rw [rowBoxesList_length]; decide)) = rowBoxes0 := rfl
  have hG : (rowGList[0]'(by rw [rowGList_length]; decide)) = Basis.g0 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple1_eq : simple1.all (simpleCheck 1) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes1 rowTrees1 Basis.g1 0 true simple1 simple1_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow1.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 1 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[1]'(by rw [rowTreesList_length]; decide)) = rowTrees1 := rfl
  have hB : (rowBoxesList[1]'(by rw [rowBoxesList_length]; decide)) = rowBoxes1 := rfl
  have hG : (rowGList[1]'(by rw [rowGList_length]; decide)) = Basis.g1 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple2_eq : simple2.all (simpleCheck 2) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes2 rowTrees2 Basis.g2 0 true simple2 simple2_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow2.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 2 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[2]'(by rw [rowTreesList_length]; decide)) = rowTrees2 := rfl
  have hB : (rowBoxesList[2]'(by rw [rowBoxesList_length]; decide)) = rowBoxes2 := rfl
  have hG : (rowGList[2]'(by rw [rowGList_length]; decide)) = Basis.g2 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple3_eq : simple3.all (simpleCheck 3) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes3 rowTrees3 Basis.g3 0 true simple3 simple3_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow3.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 3 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[3]'(by rw [rowTreesList_length]; decide)) = rowTrees3 := rfl
  have hB : (rowBoxesList[3]'(by rw [rowBoxesList_length]; decide)) = rowBoxes3 := rfl
  have hG : (rowGList[3]'(by rw [rowGList_length]; decide)) = Basis.g3 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple4_eq : simple4.all (simpleCheck 4) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes4 rowTrees4 Basis.g4 0 true simple4 simple4_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow4.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 4 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[4]'(by rw [rowTreesList_length]; decide)) = rowTrees4 := rfl
  have hB : (rowBoxesList[4]'(by rw [rowBoxesList_length]; decide)) = rowBoxes4 := rfl
  have hG : (rowGList[4]'(by rw [rowGList_length]; decide)) = Basis.g4 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple5_eq : simple5.all (simpleCheck 5) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes5 rowTrees5 Basis.g5 0 true simple5 simple5_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow5.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 5 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[5]'(by rw [rowTreesList_length]; decide)) = rowTrees5 := rfl
  have hB : (rowBoxesList[5]'(by rw [rowBoxesList_length]; decide)) = rowBoxes5 := rfl
  have hG : (rowGList[5]'(by rw [rowGList_length]; decide)) = Basis.g5 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple6_eq : simple6.all (simpleCheck 6) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes6 rowTrees6 Basis.g6 0 true simple6 simple6_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow6.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 6 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[6]'(by rw [rowTreesList_length]; decide)) = rowTrees6 := rfl
  have hB : (rowBoxesList[6]'(by rw [rowBoxesList_length]; decide)) = rowBoxes6 := rfl
  have hG : (rowGList[6]'(by rw [rowGList_length]; decide)) = Basis.g6 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple7_eq : simple7.all (simpleCheck 7) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes7 rowTrees7 Basis.g7 0 true simple7 simple7_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow7.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 7 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[7]'(by rw [rowTreesList_length]; decide)) = rowTrees7 := rfl
  have hB : (rowBoxesList[7]'(by rw [rowBoxesList_length]; decide)) = rowBoxes7 := rfl
  have hG : (rowGList[7]'(by rw [rowGList_length]; decide)) = Basis.g7 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple8_eq : simple8.all (simpleCheck 8) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes8 rowTrees8 Basis.g8 0 true simple8 simple8_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow8.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 8 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[8]'(by rw [rowTreesList_length]; decide)) = rowTrees8 := rfl
  have hB : (rowBoxesList[8]'(by rw [rowBoxesList_length]; decide)) = rowBoxes8 := rfl
  have hG : (rowGList[8]'(by rw [rowGList_length]; decide)) = Basis.g8 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple9_eq : simple9.all (simpleCheck 9) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes9 rowTrees9 Basis.g9 0 true simple9 simple9_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow9.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 9 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[9]'(by rw [rowTreesList_length]; decide)) = rowTrees9 := rfl
  have hB : (rowBoxesList[9]'(by rw [rowBoxesList_length]; decide)) = rowBoxes9 := rfl
  have hG : (rowGList[9]'(by rw [rowGList_length]; decide)) = Basis.g9 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple10_eq : simple10.all (simpleCheck 10) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes10 rowTrees10 Basis.g10 0 true simple10 simple10_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow10.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 10 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[10]'(by rw [rowTreesList_length]; decide)) = rowTrees10 := rfl
  have hB : (rowBoxesList[10]'(by rw [rowBoxesList_length]; decide)) = rowBoxes10 := rfl
  have hG : (rowGList[10]'(by rw [rowGList_length]; decide)) = Basis.g10 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple11_eq : simple11.all (simpleCheck 11) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes11 rowTrees11 Basis.g11 0 true simple11 simple11_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow11.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 11 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[11]'(by rw [rowTreesList_length]; decide)) = rowTrees11 := rfl
  have hB : (rowBoxesList[11]'(by rw [rowBoxesList_length]; decide)) = rowBoxes11 := rfl
  have hG : (rowGList[11]'(by rw [rowGList_length]; decide)) = Basis.g11 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple12_eq : simple12.all (simpleCheck 12) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes12 rowTrees12 Basis.g12 0 true simple12 simple12_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow12.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 12 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[12]'(by rw [rowTreesList_length]; decide)) = rowTrees12 := rfl
  have hB : (rowBoxesList[12]'(by rw [rowBoxesList_length]; decide)) = rowBoxes12 := rfl
  have hG : (rowGList[12]'(by rw [rowGList_length]; decide)) = Basis.g12 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple13_eq : simple13.all (simpleCheck 13) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes13 rowTrees13 Basis.g13 0 true simple13 simple13_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow13.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 13 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[13]'(by rw [rowTreesList_length]; decide)) = rowTrees13 := rfl
  have hB : (rowBoxesList[13]'(by rw [rowBoxesList_length]; decide)) = rowBoxes13 := rfl
  have hG : (rowGList[13]'(by rw [rowGList_length]; decide)) = Basis.g13 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple14_eq : simple14.all (simpleCheck 14) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes14 rowTrees14 Basis.g14 0 true simple14 simple14_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow14.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 14 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[14]'(by rw [rowTreesList_length]; decide)) = rowTrees14 := rfl
  have hB : (rowBoxesList[14]'(by rw [rowBoxesList_length]; decide)) = rowBoxes14 := rfl
  have hG : (rowGList[14]'(by rw [rowGList_length]; decide)) = Basis.g14 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple15_eq : simple15.all (simpleCheck 15) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes15 rowTrees15 Basis.g15 0 true simple15 simple15_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow15.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 15 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[15]'(by rw [rowTreesList_length]; decide)) = rowTrees15 := rfl
  have hB : (rowBoxesList[15]'(by rw [rowBoxesList_length]; decide)) = rowBoxes15 := rfl
  have hG : (rowGList[15]'(by rw [rowGList_length]; decide)) = Basis.g15 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple16_eq : simple16.all (simpleCheck 16) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes16 rowTrees16 Basis.g16 0 true simple16 simple16_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow16.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 16 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[16]'(by rw [rowTreesList_length]; decide)) = rowTrees16 := rfl
  have hB : (rowBoxesList[16]'(by rw [rowBoxesList_length]; decide)) = rowBoxes16 := rfl
  have hG : (rowGList[16]'(by rw [rowGList_length]; decide)) = Basis.g16 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple17_eq : simple17.all (simpleCheck 17) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes17 rowTrees17 Basis.g17 0 true simple17 simple17_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow17.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 17 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[17]'(by rw [rowTreesList_length]; decide)) = rowTrees17 := rfl
  have hB : (rowBoxesList[17]'(by rw [rowBoxesList_length]; decide)) = rowBoxes17 := rfl
  have hG : (rowGList[17]'(by rw [rowGList_length]; decide)) = Basis.g17 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple18_eq : simple18.all (simpleCheck 18) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes18 rowTrees18 Basis.g18 0 true simple18 simple18_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow18.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 18 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[18]'(by rw [rowTreesList_length]; decide)) = rowTrees18 := rfl
  have hB : (rowBoxesList[18]'(by rw [rowBoxesList_length]; decide)) = rowBoxes18 := rfl
  have hG : (rowGList[18]'(by rw [rowGList_length]; decide)) = Basis.g18 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple19_eq : simple19.all (simpleCheck 19) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes19 rowTrees19 Basis.g19 0 true simple19 simple19_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow19.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 19 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[19]'(by rw [rowTreesList_length]; decide)) = rowTrees19 := rfl
  have hB : (rowBoxesList[19]'(by rw [rowBoxesList_length]; decide)) = rowBoxes19 := rfl
  have hG : (rowGList[19]'(by rw [rowGList_length]; decide)) = Basis.g19 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple20_eq : simple20.all (simpleCheck 20) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes20 rowTrees20 Basis.g20 0 true simple20 simple20_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow20.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 20 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[20]'(by rw [rowTreesList_length]; decide)) = rowTrees20 := rfl
  have hB : (rowBoxesList[20]'(by rw [rowBoxesList_length]; decide)) = rowBoxes20 := rfl
  have hG : (rowGList[20]'(by rw [rowGList_length]; decide)) = Basis.g20 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple21_eq : simple21.all (simpleCheck 21) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes21 rowTrees21 Basis.g21 0 true simple21 simple21_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow21.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 21 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[21]'(by rw [rowTreesList_length]; decide)) = rowTrees21 := rfl
  have hB : (rowBoxesList[21]'(by rw [rowBoxesList_length]; decide)) = rowBoxes21 := rfl
  have hG : (rowGList[21]'(by rw [rowGList_length]; decide)) = Basis.g21 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple22_eq : simple22.all (simpleCheck 22) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes22 rowTrees22 Basis.g22 0 true simple22 simple22_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow22.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 22 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[22]'(by rw [rowTreesList_length]; decide)) = rowTrees22 := rfl
  have hB : (rowBoxesList[22]'(by rw [rowBoxesList_length]; decide)) = rowBoxes22 := rfl
  have hG : (rowGList[22]'(by rw [rowGList_length]; decide)) = Basis.g22 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple23_eq : simple23.all (simpleCheck 23) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes23 rowTrees23 Basis.g23 0 true simple23 simple23_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow23.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 23 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[23]'(by rw [rowTreesList_length]; decide)) = rowTrees23 := rfl
  have hB : (rowBoxesList[23]'(by rw [rowBoxesList_length]; decide)) = rowBoxes23 := rfl
  have hG : (rowGList[23]'(by rw [rowGList_length]; decide)) = Basis.g23 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple24_eq : simple24.all (simpleCheck 24) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes24 rowTrees24 Basis.g24 0 true simple24 simple24_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow24.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 24 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[24]'(by rw [rowTreesList_length]; decide)) = rowTrees24 := rfl
  have hB : (rowBoxesList[24]'(by rw [rowBoxesList_length]; decide)) = rowBoxes24 := rfl
  have hG : (rowGList[24]'(by rw [rowGList_length]; decide)) = Basis.g24 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple25_eq : simple25.all (simpleCheck 25) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes25 rowTrees25 Basis.g25 0 true simple25 simple25_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow25.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 25 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[25]'(by rw [rowTreesList_length]; decide)) = rowTrees25 := rfl
  have hB : (rowBoxesList[25]'(by rw [rowBoxesList_length]; decide)) = rowBoxes25 := rfl
  have hG : (rowGList[25]'(by rw [rowGList_length]; decide)) = Basis.g25 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple26_eq : simple26.all (simpleCheck 26) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes26 rowTrees26 Basis.g26 0 true simple26 simple26_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow26.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 26 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[26]'(by rw [rowTreesList_length]; decide)) = rowTrees26 := rfl
  have hB : (rowBoxesList[26]'(by rw [rowBoxesList_length]; decide)) = rowBoxes26 := rfl
  have hG : (rowGList[26]'(by rw [rowGList_length]; decide)) = Basis.g26 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple27_eq : simple27.all (simpleCheck 27) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes27 rowTrees27 Basis.g27 0 true simple27 simple27_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow27.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 27 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[27]'(by rw [rowTreesList_length]; decide)) = rowTrees27 := rfl
  have hB : (rowBoxesList[27]'(by rw [rowBoxesList_length]; decide)) = rowBoxes27 := rfl
  have hG : (rowGList[27]'(by rw [rowGList_length]; decide)) = Basis.g27 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple28_eq : simple28.all (simpleCheck 28) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes28 rowTrees28 Basis.g28 0 true simple28 simple28_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow28.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 28 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[28]'(by rw [rowTreesList_length]; decide)) = rowTrees28 := rfl
  have hB : (rowBoxesList[28]'(by rw [rowBoxesList_length]; decide)) = rowBoxes28 := rfl
  have hG : (rowGList[28]'(by rw [rowGList_length]; decide)) = Basis.g28 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple29_eq : simple29.all (simpleCheck 29) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes29 rowTrees29 Basis.g29 0 true simple29 simple29_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow29.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 29 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[29]'(by rw [rowTreesList_length]; decide)) = rowTrees29 := rfl
  have hB : (rowBoxesList[29]'(by rw [rowBoxesList_length]; decide)) = rowBoxes29 := rfl
  have hG : (rowGList[29]'(by rw [rowGList_length]; decide)) = Basis.g29 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple30_eq : simple30.all (simpleCheck 30) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes30 rowTrees30 Basis.g30 0 true simple30 simple30_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow30.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 30 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[30]'(by rw [rowTreesList_length]; decide)) = rowTrees30 := rfl
  have hB : (rowBoxesList[30]'(by rw [rowBoxesList_length]; decide)) = rowBoxes30 := rfl
  have hG : (rowGList[30]'(by rw [rowGList_length]; decide)) = Basis.g30 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple31_eq : simple31.all (simpleCheck 31) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes31 rowTrees31 Basis.g31 0 true simple31 simple31_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow31.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 31 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[31]'(by rw [rowTreesList_length]; decide)) = rowTrees31 := rfl
  have hB : (rowBoxesList[31]'(by rw [rowBoxesList_length]; decide)) = rowBoxes31 := rfl
  have hG : (rowGList[31]'(by rw [rowGList_length]; decide)) = Basis.g31 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple32_eq : simple32.all (simpleCheck 32) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes32 rowTrees32 Basis.g32 0 true simple32 simple32_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow32.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 32 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[32]'(by rw [rowTreesList_length]; decide)) = rowTrees32 := rfl
  have hB : (rowBoxesList[32]'(by rw [rowBoxesList_length]; decide)) = rowBoxes32 := rfl
  have hG : (rowGList[32]'(by rw [rowGList_length]; decide)) = Basis.g32 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple33_eq : simple33.all (simpleCheck 33) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes33 rowTrees33 Basis.g33 0 true simple33 simple33_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow33.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 33 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[33]'(by rw [rowTreesList_length]; decide)) = rowTrees33 := rfl
  have hB : (rowBoxesList[33]'(by rw [rowBoxesList_length]; decide)) = rowBoxes33 := rfl
  have hG : (rowGList[33]'(by rw [rowGList_length]; decide)) = Basis.g33 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple34_eq : simple34.all (simpleCheck 34) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes34 rowTrees34 Basis.g34 0 true simple34 simple34_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow34.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 34 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[34]'(by rw [rowTreesList_length]; decide)) = rowTrees34 := rfl
  have hB : (rowBoxesList[34]'(by rw [rowBoxesList_length]; decide)) = rowBoxes34 := rfl
  have hG : (rowGList[34]'(by rw [rowGList_length]; decide)) = Basis.g34 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple35_eq : simple35.all (simpleCheck 35) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes35 rowTrees35 Basis.g35 0 true simple35 simple35_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow35.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 35 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[35]'(by rw [rowTreesList_length]; decide)) = rowTrees35 := rfl
  have hB : (rowBoxesList[35]'(by rw [rowBoxesList_length]; decide)) = rowBoxes35 := rfl
  have hG : (rowGList[35]'(by rw [rowGList_length]; decide)) = Basis.g35 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple36_eq : simple36.all (simpleCheck 36) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes36 rowTrees36 Basis.g36 0 true simple36 simple36_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow36.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 36 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[36]'(by rw [rowTreesList_length]; decide)) = rowTrees36 := rfl
  have hB : (rowBoxesList[36]'(by rw [rowBoxesList_length]; decide)) = rowBoxes36 := rfl
  have hG : (rowGList[36]'(by rw [rowGList_length]; decide)) = Basis.g36 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple37_eq : simple37.all (simpleCheck 37) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes37 rowTrees37 Basis.g37 0 true simple37 simple37_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow37.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 37 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[37]'(by rw [rowTreesList_length]; decide)) = rowTrees37 := rfl
  have hB : (rowBoxesList[37]'(by rw [rowBoxesList_length]; decide)) = rowBoxes37 := rfl
  have hG : (rowGList[37]'(by rw [rowGList_length]; decide)) = Basis.g37 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple38_eq : simple38.all (simpleCheck 38) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes38 rowTrees38 Basis.g38 0 true simple38 simple38_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow38.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 38 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[38]'(by rw [rowTreesList_length]; decide)) = rowTrees38 := rfl
  have hB : (rowBoxesList[38]'(by rw [rowBoxesList_length]; decide)) = rowBoxes38 := rfl
  have hG : (rowGList[38]'(by rw [rowGList_length]; decide)) = Basis.g38 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple39_eq : simple39.all (simpleCheck 39) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes39 rowTrees39 Basis.g39 0 true simple39 simple39_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow39.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 39 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[39]'(by rw [rowTreesList_length]; decide)) = rowTrees39 := rfl
  have hB : (rowBoxesList[39]'(by rw [rowBoxesList_length]; decide)) = rowBoxes39 := rfl
  have hG : (rowGList[39]'(by rw [rowGList_length]; decide)) = Basis.g39 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple40_eq : simple40.all (simpleCheck 40) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes40 rowTrees40 Basis.g40 0 true simple40 simple40_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow40.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 40 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[40]'(by rw [rowTreesList_length]; decide)) = rowTrees40 := rfl
  have hB : (rowBoxesList[40]'(by rw [rowBoxesList_length]; decide)) = rowBoxes40 := rfl
  have hG : (rowGList[40]'(by rw [rowGList_length]; decide)) = Basis.g40 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple41_eq : simple41.all (simpleCheck 41) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes41 rowTrees41 Basis.g41 0 true simple41 simple41_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow41.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 41 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[41]'(by rw [rowTreesList_length]; decide)) = rowTrees41 := rfl
  have hB : (rowBoxesList[41]'(by rw [rowBoxesList_length]; decide)) = rowBoxes41 := rfl
  have hG : (rowGList[41]'(by rw [rowGList_length]; decide)) = Basis.g41 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple42_eq : simple42.all (simpleCheck 42) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes42 rowTrees42 Basis.g42 0 true simple42 simple42_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow42.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 42 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[42]'(by rw [rowTreesList_length]; decide)) = rowTrees42 := rfl
  have hB : (rowBoxesList[42]'(by rw [rowBoxesList_length]; decide)) = rowBoxes42 := rfl
  have hG : (rowGList[42]'(by rw [rowGList_length]; decide)) = Basis.g42 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple43_eq : simple43.all (simpleCheck 43) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes43 rowTrees43 Basis.g43 0 true simple43 simple43_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow43.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 43 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[43]'(by rw [rowTreesList_length]; decide)) = rowTrees43 := rfl
  have hB : (rowBoxesList[43]'(by rw [rowBoxesList_length]; decide)) = rowBoxes43 := rfl
  have hG : (rowGList[43]'(by rw [rowGList_length]; decide)) = Basis.g43 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple44_eq : simple44.all (simpleCheck 44) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes44 rowTrees44 Basis.g44 0 true simple44 simple44_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow44.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 44 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[44]'(by rw [rowTreesList_length]; decide)) = rowTrees44 := rfl
  have hB : (rowBoxesList[44]'(by rw [rowBoxesList_length]; decide)) = rowBoxes44 := rfl
  have hG : (rowGList[44]'(by rw [rowGList_length]; decide)) = Basis.g44 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple45_eq : simple45.all (simpleCheck 45) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes45 rowTrees45 Basis.g45 0 true simple45 simple45_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow45.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 45 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[45]'(by rw [rowTreesList_length]; decide)) = rowTrees45 := rfl
  have hB : (rowBoxesList[45]'(by rw [rowBoxesList_length]; decide)) = rowBoxes45 := rfl
  have hG : (rowGList[45]'(by rw [rowGList_length]; decide)) = Basis.g45 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple46_eq : simple46.all (simpleCheck 46) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes46 rowTrees46 Basis.g46 0 true simple46 simple46_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow46.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 46 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[46]'(by rw [rowTreesList_length]; decide)) = rowTrees46 := rfl
  have hB : (rowBoxesList[46]'(by rw [rowBoxesList_length]; decide)) = rowBoxes46 := rfl
  have hG : (rowGList[46]'(by rw [rowGList_length]; decide)) = Basis.g46 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple47_eq : simple47.all (simpleCheck 47) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes47 rowTrees47 Basis.g47 0 true simple47 simple47_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow47.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 47 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[47]'(by rw [rowTreesList_length]; decide)) = rowTrees47 := rfl
  have hB : (rowBoxesList[47]'(by rw [rowBoxesList_length]; decide)) = rowBoxes47 := rfl
  have hG : (rowGList[47]'(by rw [rowGList_length]; decide)) = Basis.g47 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple48_eq : simple48.all (simpleCheck 48) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes48 rowTrees48 Basis.g48 0 true simple48 simple48_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow48.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 48 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[48]'(by rw [rowTreesList_length]; decide)) = rowTrees48 := rfl
  have hB : (rowBoxesList[48]'(by rw [rowBoxesList_length]; decide)) = rowBoxes48 := rfl
  have hG : (rowGList[48]'(by rw [rowGList_length]; decide)) = Basis.g48 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple49_eq : simple49.all (simpleCheck 49) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes49 rowTrees49 Basis.g49 0 true simple49 simple49_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow49.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 49 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[49]'(by rw [rowTreesList_length]; decide)) = rowTrees49 := rfl
  have hB : (rowBoxesList[49]'(by rw [rowBoxesList_length]; decide)) = rowBoxes49 := rfl
  have hG : (rowGList[49]'(by rw [rowGList_length]; decide)) = Basis.g49 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple50_eq : simple50.all (simpleCheck 50) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes50 rowTrees50 Basis.g50 0 true simple50 simple50_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow50.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 50 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[50]'(by rw [rowTreesList_length]; decide)) = rowTrees50 := rfl
  have hB : (rowBoxesList[50]'(by rw [rowBoxesList_length]; decide)) = rowBoxes50 := rfl
  have hG : (rowGList[50]'(by rw [rowGList_length]; decide)) = Basis.g50 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple51_eq : simple51.all (simpleCheck 51) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes51 rowTrees51 Basis.g51 0 true simple51 simple51_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow51.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 51 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[51]'(by rw [rowTreesList_length]; decide)) = rowTrees51 := rfl
  have hB : (rowBoxesList[51]'(by rw [rowBoxesList_length]; decide)) = rowBoxes51 := rfl
  have hG : (rowGList[51]'(by rw [rowGList_length]; decide)) = Basis.g51 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple52_eq : simple52.all (simpleCheck 52) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes52 rowTrees52 Basis.g52 0 true simple52 simple52_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow52.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 52 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[52]'(by rw [rowTreesList_length]; decide)) = rowTrees52 := rfl
  have hB : (rowBoxesList[52]'(by rw [rowBoxesList_length]; decide)) = rowBoxes52 := rfl
  have hG : (rowGList[52]'(by rw [rowGList_length]; decide)) = Basis.g52 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple53_eq : simple53.all (simpleCheck 53) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes53 rowTrees53 Basis.g53 0 true simple53 simple53_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow53.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 53 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[53]'(by rw [rowTreesList_length]; decide)) = rowTrees53 := rfl
  have hB : (rowBoxesList[53]'(by rw [rowBoxesList_length]; decide)) = rowBoxes53 := rfl
  have hG : (rowGList[53]'(by rw [rowGList_length]; decide)) = Basis.g53 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple54_eq : simple54.all (simpleCheck 54) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes54 rowTrees54 Basis.g54 0 true simple54 simple54_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow54.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 54 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[54]'(by rw [rowTreesList_length]; decide)) = rowTrees54 := rfl
  have hB : (rowBoxesList[54]'(by rw [rowBoxesList_length]; decide)) = rowBoxes54 := rfl
  have hG : (rowGList[54]'(by rw [rowGList_length]; decide)) = Basis.g54 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple55_eq : simple55.all (simpleCheck 55) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes55 rowTrees55 Basis.g55 0 true simple55 simple55_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow55.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 55 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[55]'(by rw [rowTreesList_length]; decide)) = rowTrees55 := rfl
  have hB : (rowBoxesList[55]'(by rw [rowBoxesList_length]; decide)) = rowBoxes55 := rfl
  have hG : (rowGList[55]'(by rw [rowGList_length]; decide)) = Basis.g55 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple56_eq : simple56.all (simpleCheck 56) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes56 rowTrees56 Basis.g56 0 true simple56 simple56_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow56.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 56 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[56]'(by rw [rowTreesList_length]; decide)) = rowTrees56 := rfl
  have hB : (rowBoxesList[56]'(by rw [rowBoxesList_length]; decide)) = rowBoxes56 := rfl
  have hG : (rowGList[56]'(by rw [rowGList_length]; decide)) = Basis.g56 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple57_eq : simple57.all (simpleCheck 57) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes57 rowTrees57 Basis.g57 0 true simple57 simple57_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow57.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 57 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[57]'(by rw [rowTreesList_length]; decide)) = rowTrees57 := rfl
  have hB : (rowBoxesList[57]'(by rw [rowBoxesList_length]; decide)) = rowBoxes57 := rfl
  have hG : (rowGList[57]'(by rw [rowGList_length]; decide)) = Basis.g57 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple58_eq : simple58.all (simpleCheck 58) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes58 rowTrees58 Basis.g58 0 true simple58 simple58_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow58.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 58 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[58]'(by rw [rowTreesList_length]; decide)) = rowTrees58 := rfl
  have hB : (rowBoxesList[58]'(by rw [rowBoxesList_length]; decide)) = rowBoxes58 := rfl
  have hG : (rowGList[58]'(by rw [rowGList_length]; decide)) = Basis.g58 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple59_eq : simple59.all (simpleCheck 59) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes59 rowTrees59 Basis.g59 0 true simple59 simple59_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow59.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 59 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[59]'(by rw [rowTreesList_length]; decide)) = rowTrees59 := rfl
  have hB : (rowBoxesList[59]'(by rw [rowBoxesList_length]; decide)) = rowBoxes59 := rfl
  have hG : (rowGList[59]'(by rw [rowGList_length]; decide)) = Basis.g59 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple60_eq : simple60.all (simpleCheck 60) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes60 rowTrees60 Basis.g60 0 true simple60 simple60_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow60.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 60 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[60]'(by rw [rowTreesList_length]; decide)) = rowTrees60 := rfl
  have hB : (rowBoxesList[60]'(by rw [rowBoxesList_length]; decide)) = rowBoxes60 := rfl
  have hG : (rowGList[60]'(by rw [rowGList_length]; decide)) = Basis.g60 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple61_eq : simple61.all (simpleCheck 61) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes61 rowTrees61 Basis.g61 0 true simple61 simple61_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow61.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 61 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[61]'(by rw [rowTreesList_length]; decide)) = rowTrees61 := rfl
  have hB : (rowBoxesList[61]'(by rw [rowBoxesList_length]; decide)) = rowBoxes61 := rfl
  have hG : (rowGList[61]'(by rw [rowGList_length]; decide)) = Basis.g61 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple62_eq : simple62.all (simpleCheck 62) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes62 rowTrees62 Basis.g62 0 true simple62 simple62_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow62.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 62 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[62]'(by rw [rowTreesList_length]; decide)) = rowTrees62 := rfl
  have hB : (rowBoxesList[62]'(by rw [rowBoxesList_length]; decide)) = rowBoxes62 := rfl
  have hG : (rowGList[62]'(by rw [rowGList_length]; decide)) = Basis.g62 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple63_eq : simple63.all (simpleCheck 63) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes63 rowTrees63 Basis.g63 0 true simple63 simple63_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow63.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 63 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[63]'(by rw [rowTreesList_length]; decide)) = rowTrees63 := rfl
  have hB : (rowBoxesList[63]'(by rw [rowBoxesList_length]; decide)) = rowBoxes63 := rfl
  have hG : (rowGList[63]'(by rw [rowGList_length]; decide)) = Basis.g63 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple64_eq : simple64.all (simpleCheck 64) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes64 rowTrees64 Basis.g64 0 true simple64 simple64_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow64.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 64 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[64]'(by rw [rowTreesList_length]; decide)) = rowTrees64 := rfl
  have hB : (rowBoxesList[64]'(by rw [rowBoxesList_length]; decide)) = rowBoxes64 := rfl
  have hG : (rowGList[64]'(by rw [rowGList_length]; decide)) = Basis.g64 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple65_eq : simple65.all (simpleCheck 65) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes65 rowTrees65 Basis.g65 0 true simple65 simple65_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow65.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 65 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[65]'(by rw [rowTreesList_length]; decide)) = rowTrees65 := rfl
  have hB : (rowBoxesList[65]'(by rw [rowBoxesList_length]; decide)) = rowBoxes65 := rfl
  have hG : (rowGList[65]'(by rw [rowGList_length]; decide)) = Basis.g65 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple66_eq : simple66.all (simpleCheck 66) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes66 rowTrees66 Basis.g66 0 true simple66 simple66_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow66.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 66 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[66]'(by rw [rowTreesList_length]; decide)) = rowTrees66 := rfl
  have hB : (rowBoxesList[66]'(by rw [rowBoxesList_length]; decide)) = rowBoxes66 := rfl
  have hG : (rowGList[66]'(by rw [rowGList_length]; decide)) = Basis.g66 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple67_eq : simple67.all (simpleCheck 67) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes67 rowTrees67 Basis.g67 0 true simple67 simple67_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow67.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 67 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[67]'(by rw [rowTreesList_length]; decide)) = rowTrees67 := rfl
  have hB : (rowBoxesList[67]'(by rw [rowBoxesList_length]; decide)) = rowBoxes67 := rfl
  have hG : (rowGList[67]'(by rw [rowGList_length]; decide)) = Basis.g67 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple68_eq : simple68.all (simpleCheck 68) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes68 rowTrees68 Basis.g68 0 true simple68 simple68_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow68.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 68 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[68]'(by rw [rowTreesList_length]; decide)) = rowTrees68 := rfl
  have hB : (rowBoxesList[68]'(by rw [rowBoxesList_length]; decide)) = rowBoxes68 := rfl
  have hG : (rowGList[68]'(by rw [rowGList_length]; decide)) = Basis.g68 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple69_eq : simple69.all (simpleCheck 69) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes69 rowTrees69 Basis.g69 0 true simple69 simple69_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow69.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 69 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[69]'(by rw [rowTreesList_length]; decide)) = rowTrees69 := rfl
  have hB : (rowBoxesList[69]'(by rw [rowBoxesList_length]; decide)) = rowBoxes69 := rfl
  have hG : (rowGList[69]'(by rw [rowGList_length]; decide)) = Basis.g69 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple70_eq : simple70.all (simpleCheck 70) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes70 rowTrees70 Basis.g70 0 true simple70 simple70_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow70.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 70 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[70]'(by rw [rowTreesList_length]; decide)) = rowTrees70 := rfl
  have hB : (rowBoxesList[70]'(by rw [rowBoxesList_length]; decide)) = rowBoxes70 := rfl
  have hG : (rowGList[70]'(by rw [rowGList_length]; decide)) = Basis.g70 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple71_eq : simple71.all (simpleCheck 71) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes71 rowTrees71 Basis.g71 0 true simple71 simple71_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow71.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 71 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[71]'(by rw [rowTreesList_length]; decide)) = rowTrees71 := rfl
  have hB : (rowBoxesList[71]'(by rw [rowBoxesList_length]; decide)) = rowBoxes71 := rfl
  have hG : (rowGList[71]'(by rw [rowGList_length]; decide)) = Basis.g71 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple72_eq : simple72.all (simpleCheck 72) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes72 rowTrees72 Basis.g72 0 true simple72 simple72_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow72.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 72 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[72]'(by rw [rowTreesList_length]; decide)) = rowTrees72 := rfl
  have hB : (rowBoxesList[72]'(by rw [rowBoxesList_length]; decide)) = rowBoxes72 := rfl
  have hG : (rowGList[72]'(by rw [rowGList_length]; decide)) = Basis.g72 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple73_eq : simple73.all (simpleCheck 73) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes73 rowTrees73 Basis.g73 0 true simple73 simple73_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow73.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 73 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[73]'(by rw [rowTreesList_length]; decide)) = rowTrees73 := rfl
  have hB : (rowBoxesList[73]'(by rw [rowBoxesList_length]; decide)) = rowBoxes73 := rfl
  have hG : (rowGList[73]'(by rw [rowGList_length]; decide)) = Basis.g73 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple74_eq : simple74.all (simpleCheck 74) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes74 rowTrees74 Basis.g74 0 true simple74 simple74_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow74.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 74 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[74]'(by rw [rowTreesList_length]; decide)) = rowTrees74 := rfl
  have hB : (rowBoxesList[74]'(by rw [rowBoxesList_length]; decide)) = rowBoxes74 := rfl
  have hG : (rowGList[74]'(by rw [rowGList_length]; decide)) = Basis.g74 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple75_eq : simple75.all (simpleCheck 75) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes75 rowTrees75 Basis.g75 0 true simple75 simple75_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow75.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 75 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[75]'(by rw [rowTreesList_length]; decide)) = rowTrees75 := rfl
  have hB : (rowBoxesList[75]'(by rw [rowBoxesList_length]; decide)) = rowBoxes75 := rfl
  have hG : (rowGList[75]'(by rw [rowGList_length]; decide)) = Basis.g75 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple76_eq : simple76.all (simpleCheck 76) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes76 rowTrees76 Basis.g76 0 true simple76 simple76_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow76.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 76 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[76]'(by rw [rowTreesList_length]; decide)) = rowTrees76 := rfl
  have hB : (rowBoxesList[76]'(by rw [rowBoxesList_length]; decide)) = rowBoxes76 := rfl
  have hG : (rowGList[76]'(by rw [rowGList_length]; decide)) = Basis.g76 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple77_eq : simple77.all (simpleCheck 77) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes77 rowTrees77 Basis.g77 0 true simple77 simple77_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow77.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 77 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[77]'(by rw [rowTreesList_length]; decide)) = rowTrees77 := rfl
  have hB : (rowBoxesList[77]'(by rw [rowBoxesList_length]; decide)) = rowBoxes77 := rfl
  have hG : (rowGList[77]'(by rw [rowGList_length]; decide)) = Basis.g77 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple78_eq : simple78.all (simpleCheck 78) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes78 rowTrees78 Basis.g78 0 true simple78 simple78_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow78.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 78 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[78]'(by rw [rowTreesList_length]; decide)) = rowTrees78 := rfl
  have hB : (rowBoxesList[78]'(by rw [rowBoxesList_length]; decide)) = rowBoxes78 := rfl
  have hG : (rowGList[78]'(by rw [rowGList_length]; decide)) = Basis.g78 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple79_eq : simple79.all (simpleCheck 79) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes79 rowTrees79 Basis.g79 0 true simple79 simple79_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow79.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 79 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[79]'(by rw [rowTreesList_length]; decide)) = rowTrees79 := rfl
  have hB : (rowBoxesList[79]'(by rw [rowBoxesList_length]; decide)) = rowBoxes79 := rfl
  have hG : (rowGList[79]'(by rw [rowGList_length]; decide)) = Basis.g79 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple80_eq : simple80.all (simpleCheck 80) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes80 rowTrees80 Basis.g80 0 true simple80 simple80_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow80.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 80 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[80]'(by rw [rowTreesList_length]; decide)) = rowTrees80 := rfl
  have hB : (rowBoxesList[80]'(by rw [rowBoxesList_length]; decide)) = rowBoxes80 := rfl
  have hG : (rowGList[80]'(by rw [rowGList_length]; decide)) = Basis.g80 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple81_eq : simple81.all (simpleCheck 81) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes81 rowTrees81 Basis.g81 0 true simple81 simple81_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow81.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 81 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[81]'(by rw [rowTreesList_length]; decide)) = rowTrees81 := rfl
  have hB : (rowBoxesList[81]'(by rw [rowBoxesList_length]; decide)) = rowBoxes81 := rfl
  have hG : (rowGList[81]'(by rw [rowGList_length]; decide)) = Basis.g81 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple82_eq : simple82.all (simpleCheck 82) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes82 rowTrees82 Basis.g82 0 true simple82 simple82_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow82.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 82 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[82]'(by rw [rowTreesList_length]; decide)) = rowTrees82 := rfl
  have hB : (rowBoxesList[82]'(by rw [rowBoxesList_length]; decide)) = rowBoxes82 := rfl
  have hG : (rowGList[82]'(by rw [rowGList_length]; decide)) = Basis.g82 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple83_eq : simple83.all (simpleCheck 83) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes83 rowTrees83 Basis.g83 0 true simple83 simple83_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow83.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 83 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[83]'(by rw [rowTreesList_length]; decide)) = rowTrees83 := rfl
  have hB : (rowBoxesList[83]'(by rw [rowBoxesList_length]; decide)) = rowBoxes83 := rfl
  have hG : (rowGList[83]'(by rw [rowGList_length]; decide)) = Basis.g83 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple84_eq : simple84.all (simpleCheck 84) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes84 rowTrees84 Basis.g84 0 true simple84 simple84_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow84.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 84 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[84]'(by rw [rowTreesList_length]; decide)) = rowTrees84 := rfl
  have hB : (rowBoxesList[84]'(by rw [rowBoxesList_length]; decide)) = rowBoxes84 := rfl
  have hG : (rowGList[84]'(by rw [rowGList_length]; decide)) = Basis.g84 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple85_eq : simple85.all (simpleCheck 85) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes85 rowTrees85 Basis.g85 0 true simple85 simple85_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow85.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 85 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[85]'(by rw [rowTreesList_length]; decide)) = rowTrees85 := rfl
  have hB : (rowBoxesList[85]'(by rw [rowBoxesList_length]; decide)) = rowBoxes85 := rfl
  have hG : (rowGList[85]'(by rw [rowGList_length]; decide)) = Basis.g85 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple86_eq : simple86.all (simpleCheck 86) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes86 rowTrees86 Basis.g86 0 true simple86 simple86_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow86.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 86 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[86]'(by rw [rowTreesList_length]; decide)) = rowTrees86 := rfl
  have hB : (rowBoxesList[86]'(by rw [rowBoxesList_length]; decide)) = rowBoxes86 := rfl
  have hG : (rowGList[86]'(by rw [rowGList_length]; decide)) = Basis.g86 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple87_eq : simple87.all (simpleCheck 87) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes87 rowTrees87 Basis.g87 0 true simple87 simple87_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow87.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 87 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[87]'(by rw [rowTreesList_length]; decide)) = rowTrees87 := rfl
  have hB : (rowBoxesList[87]'(by rw [rowBoxesList_length]; decide)) = rowBoxes87 := rfl
  have hG : (rowGList[87]'(by rw [rowGList_length]; decide)) = Basis.g87 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple88_eq : simple88.all (simpleCheck 88) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes88 rowTrees88 Basis.g88 0 true simple88 simple88_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow88.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 88 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[88]'(by rw [rowTreesList_length]; decide)) = rowTrees88 := rfl
  have hB : (rowBoxesList[88]'(by rw [rowBoxesList_length]; decide)) = rowBoxes88 := rfl
  have hG : (rowGList[88]'(by rw [rowGList_length]; decide)) = Basis.g88 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple89_eq : simple89.all (simpleCheck 89) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes89 rowTrees89 Basis.g89 0 true simple89 simple89_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow89.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 89 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[89]'(by rw [rowTreesList_length]; decide)) = rowTrees89 := rfl
  have hB : (rowBoxesList[89]'(by rw [rowBoxesList_length]; decide)) = rowBoxes89 := rfl
  have hG : (rowGList[89]'(by rw [rowGList_length]; decide)) = Basis.g89 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple90_eq : simple90.all (simpleCheck 90) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes90 rowTrees90 Basis.g90 0 true simple90 simple90_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow90.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 90 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[90]'(by rw [rowTreesList_length]; decide)) = rowTrees90 := rfl
  have hB : (rowBoxesList[90]'(by rw [rowBoxesList_length]; decide)) = rowBoxes90 := rfl
  have hG : (rowGList[90]'(by rw [rowGList_length]; decide)) = Basis.g90 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple91_eq : simple91.all (simpleCheck 91) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes91 rowTrees91 Basis.g91 0 true simple91 simple91_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow91.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 91 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[91]'(by rw [rowTreesList_length]; decide)) = rowTrees91 := rfl
  have hB : (rowBoxesList[91]'(by rw [rowBoxesList_length]; decide)) = rowBoxes91 := rfl
  have hG : (rowGList[91]'(by rw [rowGList_length]; decide)) = Basis.g91 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple92_eq : simple92.all (simpleCheck 92) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes92 rowTrees92 Basis.g92 0 true simple92 simple92_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow92.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 92 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[92]'(by rw [rowTreesList_length]; decide)) = rowTrees92 := rfl
  have hB : (rowBoxesList[92]'(by rw [rowBoxesList_length]; decide)) = rowBoxes92 := rfl
  have hG : (rowGList[92]'(by rw [rowGList_length]; decide)) = Basis.g92 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple93_eq : simple93.all (simpleCheck 93) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes93 rowTrees93 Basis.g93 0 true simple93 simple93_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow93.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 93 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[93]'(by rw [rowTreesList_length]; decide)) = rowTrees93 := rfl
  have hB : (rowBoxesList[93]'(by rw [rowBoxesList_length]; decide)) = rowBoxes93 := rfl
  have hG : (rowGList[93]'(by rw [rowGList_length]; decide)) = Basis.g93 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple94_eq : simple94.all (simpleCheck 94) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes94 rowTrees94 Basis.g94 0 true simple94 simple94_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow94.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 94 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[94]'(by rw [rowTreesList_length]; decide)) = rowTrees94 := rfl
  have hB : (rowBoxesList[94]'(by rw [rowBoxesList_length]; decide)) = rowBoxes94 := rfl
  have hG : (rowGList[94]'(by rw [rowGList_length]; decide)) = Basis.g94 := rfl
  rw [hT, hB, hG]
  exact htest
theorem simple95_eq : simple95.all (simpleCheck 95) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨n, hn, hkn, htest⟩ :=
    scanFull_sound rowBoxes95 rowTrees95 Basis.g95 0 true simple95 simple95_scan k hk
  have hn194 : n < 194 := by
    have hl := lenRow95.1
    omega
  rw [show k = n by omega]
  rw [simpleCheck_eq_row 95 n
    (by rw [rowTreesList_length]; decide)
    (by rw [rowBoxesList_length]; decide)
    (by rw [rowGList_length]; decide) hn194]
  have hT : (rowTreesList[95]'(by rw [rowTreesList_length]; decide)) = rowTrees95 := rfl
  have hB : (rowBoxesList[95]'(by rw [rowBoxesList_length]; decide)) = rowBoxes95 := rfl
  have hG : (rowGList[95]'(by rw [rowGList_length]; decide)) = Basis.g95 := rfl
  rw [hT, hB, hG]
  exact htest

theorem simpleRows_ok : (List.range 96).all (fun i =>
    (simpleRows[i]?.getD []).all (simpleCheck i)) = true := by
  rw [show List.range 96 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨simple0_eq, simple1_eq, simple2_eq, simple3_eq, simple4_eq, simple5_eq, simple6_eq, simple7_eq, simple8_eq, simple9_eq, simple10_eq, simple11_eq, simple12_eq, simple13_eq, simple14_eq, simple15_eq, simple16_eq, simple17_eq, simple18_eq, simple19_eq, simple20_eq, simple21_eq, simple22_eq, simple23_eq, simple24_eq, simple25_eq, simple26_eq, simple27_eq, simple28_eq, simple29_eq, simple30_eq, simple31_eq, simple32_eq, simple33_eq, simple34_eq, simple35_eq, simple36_eq, simple37_eq, simple38_eq, simple39_eq, simple40_eq, simple41_eq, simple42_eq, simple43_eq, simple44_eq, simple45_eq, simple46_eq, simple47_eq, simple48_eq, simple49_eq, simple50_eq, simple51_eq, simple52_eq, simple53_eq, simple54_eq, simple55_eq, simple56_eq, simple57_eq, simple58_eq, simple59_eq, simple60_eq, simple61_eq, simple62_eq, simple63_eq, simple64_eq, simple65_eq, simple66_eq, simple67_eq, simple68_eq, simple69_eq, simple70_eq, simple71_eq, simple72_eq, simple73_eq, simple74_eq, simple75_eq, simple76_eq, simple77_eq, simple78_eq, simple79_eq, simple80_eq, simple81_eq, simple82_eq, simple83_eq, simple84_eq, simple85_eq, simple86_eq, simple87_eq, simple88_eq, simple89_eq, simple90_eq, simple91_eq, simple92_eq, simple93_eq, simple94_eq, simple95_eq, True.intro⟩

theorem simple_count : (simpleRows.map List.length).sum = 10533 ∧
    (simpleRows.all fun js => decide (js.Nodup ∧ ∀ j ∈ js, j < 194)) = true := by
  decide +kernel

end Stage8Universal.D512
