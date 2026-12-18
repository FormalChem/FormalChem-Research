import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace RefinedBMV.Phase6R1N1.Witness
open Matrix

-- certificate_dagger4_false.json, in row order.
def G : Matrix (Fin 5) (Fin 5) GaussianInt := !![
  ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
  ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 1⟩;
  ⟨1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩;
  ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩;
  ⟨1, -1⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩]

def D : Matrix (Fin 5) (Fin 5) GaussianInt :=
  diagonal ![1, 20, 20, 20, 400]

set_option maxHeartbeats 4000000 in
theorem corner : (D ^ 2 * G * D ^ 2 * G * G ^ 2).trace.re = -69736098374 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem center : ((D * G) ^ 4).trace.re = 47764988401 := by
  decide +kernel

end RefinedBMV.Phase6R1N1.Witness
