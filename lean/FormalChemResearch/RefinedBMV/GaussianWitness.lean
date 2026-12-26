module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Witness
open Matrix

abbrev GaussianMatrix := Matrix (Fin 5) (Fin 5) GaussianInt

/-- The diagonal after clearing the denominator of the quarter-step exponential. -/
def D : GaussianMatrix := diagonal ![1, 20, 20, 20, 400]

/-- Gaussian integer entries in row order from the degree-four certificate. -/
def G : GaussianMatrix := !![
  ⟨-1,0⟩, ⟨-1,1⟩, ⟨1,1⟩, ⟨0,-1⟩, ⟨1,1⟩;
  ⟨-1,-1⟩, 0, ⟨0,-1⟩, 1, ⟨-1,1⟩;
  ⟨1,-1⟩, ⟨0,1⟩, ⟨-1,0⟩, ⟨0,1⟩, ⟨-1,0⟩;
  ⟨0,1⟩, 1, ⟨0,-1⟩, ⟨-1,0⟩, ⟨0,-1⟩;
  ⟨1,-1⟩, ⟨-1,-1⟩, ⟨-1,0⟩, ⟨0,1⟩, 1]

set_option maxHeartbeats 4000000

theorem corner : (D ^ 2 * G * D ^ 2 * G * G ^ 2).trace.re = -69736098374 := by
  decide +kernel

theorem center : ((D * G) ^ 4).trace.re = 47764988401 := by
  decide +kernel

end FormalChemResearch.RefinedBMV.Witness
