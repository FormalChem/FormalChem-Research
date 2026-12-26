module

public import FormalChemResearch.PerdewSunFx.PairedLookup
public import FormalChemResearch.PerdewSunFx.Blocks.R00
public import FormalChemResearch.PerdewSunFx.Blocks.R01
public import FormalChemResearch.PerdewSunFx.Blocks.R02
public import FormalChemResearch.PerdewSunFx.Blocks.R03
public import FormalChemResearch.PerdewSunFx.Blocks.R04
public import FormalChemResearch.PerdewSunFx.Blocks.R05
public import FormalChemResearch.PerdewSunFx.Blocks.R06
public import FormalChemResearch.PerdewSunFx.Blocks.R07
public import FormalChemResearch.PerdewSunFx.Blocks.R08
public import FormalChemResearch.PerdewSunFx.Blocks.R09
public import FormalChemResearch.PerdewSunFx.Blocks.R10
public import FormalChemResearch.PerdewSunFx.Blocks.R11
public import FormalChemResearch.PerdewSunFx.Blocks.R12
public import FormalChemResearch.PerdewSunFx.Blocks.R13
public import FormalChemResearch.PerdewSunFx.Blocks.R14
public import FormalChemResearch.PerdewSunFx.Blocks.R15
public import FormalChemResearch.PerdewSunFx.Blocks.R16
public import FormalChemResearch.PerdewSunFx.Blocks.R17
public import FormalChemResearch.PerdewSunFx.Blocks.R18
public import FormalChemResearch.PerdewSunFx.Blocks.R19
public import FormalChemResearch.PerdewSunFx.Blocks.R20
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

@[expose] def radialCache : List (List ℤ) := [
  dataR00,
  dataR01,
  dataR02,
  dataR03,
  dataR04,
  dataR05,
  dataR06,
  dataR07,
  dataR08,
  dataR09,
  dataR10,
  dataR11,
  dataR12,
  dataR13,
  dataR14,
  dataR15,
  dataR16,
  dataR17,
  dataR18,
  dataR19,
  dataR20,
  dataR21,
  dataR22,
  dataR23]

theorem radialCache_checked :
    List.Forall₂ (fun p xs => pass false (radialRows p) xs = true) radial radialCache :=
  .cons checkedR00 (
  .cons checkedR01 (
  .cons checkedR02 (
  .cons checkedR03 (
  .cons checkedR04 (
  .cons checkedR05 (
  .cons checkedR06 (
  .cons checkedR07 (
  .cons checkedR08 (
  .cons checkedR09 (
  .cons checkedR10 (
  .cons checkedR11 (
  .cons checkedR12 (
  .cons checkedR13 (
  .cons checkedR14 (
  .cons checkedR15 (
  .cons checkedR16 (
  .cons checkedR17 (
  .cons checkedR18 (
  .cons checkedR19 (
  .cons checkedR20 (
  .cons checkedR21 (
  .cons checkedR22 (
  .cons checkedR23 (
  .nil))))))))))))))))))))))))

theorem radialCache_correct {i : ℕ} {p : Edge} (h : radial[i]? = some p) :
    ∃ xs, radialCache[i]? = some xs ∧ Correct 130 false (radialPanel p) xs := by
  obtain ⟨xs,he,hx⟩ := paired_lookup radialCache_checked h
  exact ⟨xs,he,pass_correct hx⟩

end FormalChemResearch.PerdewSunFx.D128.Blocks
