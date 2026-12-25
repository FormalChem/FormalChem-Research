module

public import FormalChemResearch.RefinedBMV.Tail.Spectra

public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Clearing

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option Elab.async false

theorem identity230 (N b c X Y : ℝ) :
    polynomial N b c X Y (table 230) = cleared N b c X Y 230 := by
  norm_num [polynomial,table,term,factor,cleared,divided,endpoint,discr,Nat.factorial]
  simp only [show b*c-b = b*(c-1) by ring]
  generalize b - 1 = a, b*c - 1 = g, c - 1 = d
  ring

theorem identity302 (N b c X Y : ℝ) :
    polynomial N b c X Y (table 302) = cleared N b c X Y 302 := by
  norm_num [polynomial,table,term,factor,cleared,divided,endpoint,discr,Nat.factorial]
  simp only [show b*c-b = b*(c-1) by ring]
  generalize b - 1 = a, b*c - 1 = g, c - 1 = d
  ring

theorem identity311 (N b c X Y : ℝ) :
    polynomial N b c X Y (table 311) = cleared N b c X Y 311 := by
  norm_num [polynomial,table,term,factor,cleared,divided,endpoint,discr,Nat.factorial]
  simp only [show b*c-b = b*(c-1) by ring]
  generalize b - 1 = a, b*c - 1 = g, c - 1 = d
  ring

end FormalChemResearch.RefinedBMV.Sweep
