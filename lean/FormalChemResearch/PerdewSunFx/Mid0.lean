module

public import FormalChemResearch.PerdewSunFx.ACache
public import FormalChemResearch.PerdewSunFx.ContractCache
public import FormalChemResearch.PerdewSunFx.Blocks.M000
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.M002
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.M005
public import FormalChemResearch.PerdewSunFx.Blocks.M006
public import FormalChemResearch.PerdewSunFx.Blocks.M007
public import FormalChemResearch.PerdewSunFx.Blocks.M008
public import FormalChemResearch.PerdewSunFx.Blocks.M009
public import FormalChemResearch.PerdewSunFx.Blocks.M010
public import FormalChemResearch.PerdewSunFx.Blocks.M011
public import FormalChemResearch.PerdewSunFx.Blocks.M012
public import FormalChemResearch.PerdewSunFx.Blocks.M013
public import FormalChemResearch.PerdewSunFx.Blocks.M014
public import FormalChemResearch.PerdewSunFx.Blocks.M015
public import FormalChemResearch.PerdewSunFx.Blocks.M016
public import FormalChemResearch.PerdewSunFx.Blocks.M017
public import FormalChemResearch.PerdewSunFx.Blocks.M018
public import FormalChemResearch.PerdewSunFx.Blocks.M019
public import FormalChemResearch.PerdewSunFx.Blocks.M020
public import FormalChemResearch.PerdewSunFx.Blocks.M021
public import FormalChemResearch.PerdewSunFx.Blocks.M022
public import FormalChemResearch.PerdewSunFx.Blocks.M023
public import FormalChemResearch.PerdewSunFx.Blocks.M024

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

@[expose] def middle0 : List (List ℤ) := [
  dataM000,
  dataM001,
  dataM002,
  dataM003,
  dataM004,
  dataM005,
  dataM006,
  dataM007,
  dataM008,
  dataM009,
  dataM010,
  dataM011,
  dataM012,
  dataM013,
  dataM014,
  dataM015,
  dataM016,
  dataM017,
  dataM018,
  dataM019,
  dataM020,
  dataM021,
  dataM022,
  dataM023,
  dataM024]

theorem middle0_checked :
    List.Forall₂ (fun xs ys => middleCheck mat0 xs ys = true) angularCache middle0 :=
  .cons checkedM000 (
  .cons checkedM001 (
  .cons checkedM002 (
  .cons checkedM003 (
  .cons checkedM004 (
  .cons checkedM005 (
  .cons checkedM006 (
  .cons checkedM007 (
  .cons checkedM008 (
  .cons checkedM009 (
  .cons checkedM010 (
  .cons checkedM011 (
  .cons checkedM012 (
  .cons checkedM013 (
  .cons checkedM014 (
  .cons checkedM015 (
  .cons checkedM016 (
  .cons checkedM017 (
  .cons checkedM018 (
  .cons checkedM019 (
  .cons checkedM020 (
  .cons checkedM021 (
  .cons checkedM022 (
  .cons checkedM023 (
  .cons checkedM024 (
  .nil)))))))))))))))))))))))))

theorem middle0_correct {j : ℕ} {q : Edge} (h : angle[j]? = some q) :
    ∃ ys, middle0[j]? = some ys ∧ Correct 130 true (pre (Axis.columns false q)) ys := by
  obtain ⟨xs,hx,ha⟩ := angularCache_correct h
  obtain ⟨ys,hy,hm⟩ := paired_lookup middle0_checked hx
  exact ⟨ys,hy,middle_correct ha mat0_eq hm⟩

end FormalChemResearch.PerdewSunFx.D128.Blocks
