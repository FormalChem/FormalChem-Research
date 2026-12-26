module

public import FormalChemResearch.PerdewSunFx.ACache
public import FormalChemResearch.PerdewSunFx.ContractCache
public import FormalChemResearch.PerdewSunFx.Blocks.M100
public import FormalChemResearch.PerdewSunFx.Blocks.M101
public import FormalChemResearch.PerdewSunFx.Blocks.M102
public import FormalChemResearch.PerdewSunFx.Blocks.M103
public import FormalChemResearch.PerdewSunFx.Blocks.M104
public import FormalChemResearch.PerdewSunFx.Blocks.M105
public import FormalChemResearch.PerdewSunFx.Blocks.M106
public import FormalChemResearch.PerdewSunFx.Blocks.M107
public import FormalChemResearch.PerdewSunFx.Blocks.M108
public import FormalChemResearch.PerdewSunFx.Blocks.M109
public import FormalChemResearch.PerdewSunFx.Blocks.M110
public import FormalChemResearch.PerdewSunFx.Blocks.M111
public import FormalChemResearch.PerdewSunFx.Blocks.M112
public import FormalChemResearch.PerdewSunFx.Blocks.M113
public import FormalChemResearch.PerdewSunFx.Blocks.M114
public import FormalChemResearch.PerdewSunFx.Blocks.M115
public import FormalChemResearch.PerdewSunFx.Blocks.M116
public import FormalChemResearch.PerdewSunFx.Blocks.M117
public import FormalChemResearch.PerdewSunFx.Blocks.M118
public import FormalChemResearch.PerdewSunFx.Blocks.M119
public import FormalChemResearch.PerdewSunFx.Blocks.M120
public import FormalChemResearch.PerdewSunFx.Blocks.M121
public import FormalChemResearch.PerdewSunFx.Blocks.M122
public import FormalChemResearch.PerdewSunFx.Blocks.M123
public import FormalChemResearch.PerdewSunFx.Blocks.M124

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

@[expose] def middle1 : List (List ℤ) := [
  dataM100,
  dataM101,
  dataM102,
  dataM103,
  dataM104,
  dataM105,
  dataM106,
  dataM107,
  dataM108,
  dataM109,
  dataM110,
  dataM111,
  dataM112,
  dataM113,
  dataM114,
  dataM115,
  dataM116,
  dataM117,
  dataM118,
  dataM119,
  dataM120,
  dataM121,
  dataM122,
  dataM123,
  dataM124]

theorem middle1_checked :
    List.Forall₂ (fun xs ys => middleCheck mat1 xs ys = true) angularCache middle1 :=
  .cons checkedM100 (
  .cons checkedM101 (
  .cons checkedM102 (
  .cons checkedM103 (
  .cons checkedM104 (
  .cons checkedM105 (
  .cons checkedM106 (
  .cons checkedM107 (
  .cons checkedM108 (
  .cons checkedM109 (
  .cons checkedM110 (
  .cons checkedM111 (
  .cons checkedM112 (
  .cons checkedM113 (
  .cons checkedM114 (
  .cons checkedM115 (
  .cons checkedM116 (
  .cons checkedM117 (
  .cons checkedM118 (
  .cons checkedM119 (
  .cons checkedM120 (
  .cons checkedM121 (
  .cons checkedM122 (
  .cons checkedM123 (
  .cons checkedM124 (
  .nil)))))))))))))))))))))))))

theorem middle1_correct {j : ℕ} {q : Edge} (h : angle[j]? = some q) :
    ∃ ys, middle1[j]? = some ys ∧ Correct 130 true (pre (Axis.columns true q)) ys := by
  obtain ⟨xs,hx,ha⟩ := angularCache_correct h
  obtain ⟨ys,hy,hm⟩ := paired_lookup middle1_checked hx
  exact ⟨ys,hy,middle_correct ha mat1_eq hm⟩

end FormalChemResearch.PerdewSunFx.D128.Blocks
