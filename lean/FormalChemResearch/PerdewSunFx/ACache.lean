module

public import FormalChemResearch.PerdewSunFx.PairedLookup
public import FormalChemResearch.PerdewSunFx.Blocks.A00
public import FormalChemResearch.PerdewSunFx.Blocks.A01
public import FormalChemResearch.PerdewSunFx.Blocks.A02
public import FormalChemResearch.PerdewSunFx.Blocks.A03
public import FormalChemResearch.PerdewSunFx.Blocks.A04
public import FormalChemResearch.PerdewSunFx.Blocks.A05
public import FormalChemResearch.PerdewSunFx.Blocks.A06
public import FormalChemResearch.PerdewSunFx.Blocks.A07
public import FormalChemResearch.PerdewSunFx.Blocks.A08
public import FormalChemResearch.PerdewSunFx.Blocks.A09
public import FormalChemResearch.PerdewSunFx.Blocks.A10
public import FormalChemResearch.PerdewSunFx.Blocks.A11
public import FormalChemResearch.PerdewSunFx.Blocks.A12
public import FormalChemResearch.PerdewSunFx.Blocks.A13
public import FormalChemResearch.PerdewSunFx.Blocks.A14
public import FormalChemResearch.PerdewSunFx.Blocks.A15
public import FormalChemResearch.PerdewSunFx.Blocks.A16
public import FormalChemResearch.PerdewSunFx.Blocks.A17
public import FormalChemResearch.PerdewSunFx.Blocks.A18
public import FormalChemResearch.PerdewSunFx.Blocks.A19
public import FormalChemResearch.PerdewSunFx.Blocks.A20
public import FormalChemResearch.PerdewSunFx.Blocks.A21
public import FormalChemResearch.PerdewSunFx.Blocks.A22
public import FormalChemResearch.PerdewSunFx.Blocks.A23
public import FormalChemResearch.PerdewSunFx.Blocks.A24

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

@[expose] def angularCache : List (List ℤ) := [
  dataA00,
  dataA01,
  dataA02,
  dataA03,
  dataA04,
  dataA05,
  dataA06,
  dataA07,
  dataA08,
  dataA09,
  dataA10,
  dataA11,
  dataA12,
  dataA13,
  dataA14,
  dataA15,
  dataA16,
  dataA17,
  dataA18,
  dataA19,
  dataA20,
  dataA21,
  dataA22,
  dataA23,
  dataA24]

theorem angularCache_checked :
    List.Forall₂ (fun p xs => pass true (angularRows p) xs = true) angle angularCache :=
  .cons checkedA00 (
  .cons checkedA01 (
  .cons checkedA02 (
  .cons checkedA03 (
  .cons checkedA04 (
  .cons checkedA05 (
  .cons checkedA06 (
  .cons checkedA07 (
  .cons checkedA08 (
  .cons checkedA09 (
  .cons checkedA10 (
  .cons checkedA11 (
  .cons checkedA12 (
  .cons checkedA13 (
  .cons checkedA14 (
  .cons checkedA15 (
  .cons checkedA16 (
  .cons checkedA17 (
  .cons checkedA18 (
  .cons checkedA19 (
  .cons checkedA20 (
  .cons checkedA21 (
  .cons checkedA22 (
  .cons checkedA23 (
  .cons checkedA24 (
  .nil)))))))))))))))))))))))))

theorem angularCache_correct {i : ℕ} {p : Edge} (h : angle[i]? = some p) :
    ∃ xs, angularCache[i]? = some xs ∧ Correct 258 true (fun k => Axis.project (Axis.imaginary p k)) xs := by
  obtain ⟨xs,he,hx⟩ := paired_lookup angularCache_checked h
  exact ⟨xs,he,pass_correct hx⟩

end FormalChemResearch.PerdewSunFx.D128.Blocks
