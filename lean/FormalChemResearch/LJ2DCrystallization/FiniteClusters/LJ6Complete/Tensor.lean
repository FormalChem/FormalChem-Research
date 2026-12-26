module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Rows

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 32000000
set_option maxRecDepth 32768


theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Tensor_allEdges : (Finset.univ : Finset (Edge 6)) =
    {⟨(0,1),by decide⟩, ⟨(0,2),by decide⟩, ⟨(0,3),by decide⟩, ⟨(0,4),by decide⟩, ⟨(0,5),by decide⟩, ⟨(1,2),by decide⟩, ⟨(1,3),by decide⟩, ⟨(1,4),by decide⟩, ⟨(1,5),by decide⟩, ⟨(2,3),by decide⟩, ⟨(2,4),by decide⟩, ⟨(2,5),by decide⟩, ⟨(3,4),by decide⟩, ⟨(3,5),by decide⟩, ⟨(4,5),by decide⟩} := by decide +kernel

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Tensor_selfDist (X : Config 2 6) (i : Fin 6) : sqDist X i i = 0 := by
  simp [sqDist]

-- Twice the planar traceless tensor form.
def tensor (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : ℤ) : Row := [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 2*v0^2 + 2*v0*v1 + 2*v0*v2 + 2*v0*v3 + 2*v0*v4 + 2*v0*v5 + 2*v0*v6 + 2*v0*v7 + 2*v0*v8 + 2*v1*v5 + 2*v1*v6 + 2*v1*v7 + 2*v1*v8 + 2*v2*v5 + 2*v2*v6 + 2*v2*v7 + 2*v2*v8 + 2*v3*v5 + 2*v3*v6 + 2*v3*v7 + 2*v3*v8 + 2*v4*v5 + 2*v4*v6 + 2*v4*v7 + 2*v4*v8, -4*v0*v5 - 4*v1*v5 - 4*v2*v5 - 4*v3*v5 - 4*v4*v5, -4*v0*v6 - 4*v1*v6 - 4*v2*v6 - 4*v3*v6 - 4*v4*v6, -4*v0*v7 - 4*v1*v7 - 4*v2*v7 - 4*v3*v7 - 4*v4*v7,
    -4*v0*v8 - 4*v1*v8 - 4*v2*v8 - 4*v3*v8 - 4*v4*v8, -4*v0*v1 - 4*v1*v5 - 4*v1*v6 - 4*v1*v7 - 4*v1*v8, -4*v0*v2 - 4*v2*v5 - 4*v2*v6 - 4*v2*v7 - 4*v2*v8, -4*v0*v3 - 4*v3*v5 - 4*v3*v6 - 4*v3*v7 - 4*v3*v8, -4*v0*v4 - 4*v4*v5 - 4*v4*v6 - 4*v4*v7 - 4*v4*v8,
    -4*v0*v9 + 4*v1*v6 + 4*v2*v5, -4*v0*v10 + 4*v1*v7 + 4*v3*v5, -4*v0*v11 + 4*v1*v8 + 4*v4*v5, -4*v0*v12 + 4*v2*v7 + 4*v3*v6, -4*v0*v13 + 4*v2*v8 + 4*v4*v6,
    -4*v0*v14 + 4*v3*v8 + 4*v4*v7, 2*v0*v1 + 2*v0*v10 + 2*v0*v11 + 2*v0*v5 + 2*v0*v9 + 2*v1^2 + 2*v1*v10 + 2*v1*v11 + 2*v1*v2 + 2*v1*v3 + 2*v1*v4 + 2*v1*v5 + 2*v1*v9 + 2*v10*v2 + 2*v10*v3 + 2*v10*v4 + 2*v11*v2 + 2*v11*v3 + 2*v11*v4 + 2*v2*v5 + 2*v2*v9 + 2*v3*v5 + 2*v3*v9 + 2*v4*v5 + 2*v4*v9, -4*v0*v9 - 4*v1*v9 - 4*v2*v9 - 4*v3*v9 - 4*v4*v9, -4*v0*v10 - 4*v1*v10 - 4*v10*v2 - 4*v10*v3 - 4*v10*v4, -4*v0*v11 - 4*v1*v11 - 4*v11*v2 - 4*v11*v3 - 4*v11*v4,
    -4*v0*v1 - 4*v0*v10 - 4*v0*v11 - 4*v0*v5 - 4*v0*v9, 4*v0*v9 - 4*v1*v6 + 4*v2*v5, 4*v0*v10 - 4*v1*v7 + 4*v3*v5, 4*v0*v11 - 4*v1*v8 + 4*v4*v5, -4*v1*v2 - 4*v10*v2 - 4*v11*v2 - 4*v2*v5 - 4*v2*v9,
    -4*v1*v3 - 4*v10*v3 - 4*v11*v3 - 4*v3*v5 - 4*v3*v9, -4*v1*v4 - 4*v10*v4 - 4*v11*v4 - 4*v4*v5 - 4*v4*v9, -4*v1*v12 + 4*v10*v2 + 4*v3*v9, -4*v1*v13 + 4*v11*v2 + 4*v4*v9, -4*v1*v14 + 4*v10*v4 + 4*v11*v3,
    2*v0*v12 + 2*v0*v13 + 2*v0*v2 + 2*v0*v6 + 2*v0*v9 + 2*v1*v12 + 2*v1*v13 + 2*v1*v2 + 2*v1*v6 + 2*v1*v9 + 2*v12*v2 + 2*v12*v3 + 2*v12*v4 + 2*v13*v2 + 2*v13*v3 + 2*v13*v4 + 2*v2^2 + 2*v2*v3 + 2*v2*v4 + 2*v2*v6 + 2*v2*v9 + 2*v3*v6 + 2*v3*v9 + 2*v4*v6 + 2*v4*v9, -4*v0*v12 - 4*v1*v12 - 4*v12*v2 - 4*v12*v3 - 4*v12*v4, -4*v0*v13 - 4*v1*v13 - 4*v13*v2 - 4*v13*v3 - 4*v13*v4, 4*v0*v9 + 4*v1*v6 - 4*v2*v5, -4*v0*v12 - 4*v0*v13 - 4*v0*v2 - 4*v0*v6 - 4*v0*v9,
    4*v0*v12 - 4*v2*v7 + 4*v3*v6, 4*v0*v13 - 4*v2*v8 + 4*v4*v6, -4*v1*v12 - 4*v1*v13 - 4*v1*v2 - 4*v1*v6 - 4*v1*v9, 4*v1*v12 - 4*v10*v2 + 4*v3*v9, 4*v1*v13 - 4*v11*v2 + 4*v4*v9,
    -4*v12*v3 - 4*v13*v3 - 4*v2*v3 - 4*v3*v6 - 4*v3*v9, -4*v12*v4 - 4*v13*v4 - 4*v2*v4 - 4*v4*v6 - 4*v4*v9, 4*v12*v4 + 4*v13*v3 - 4*v14*v2, 2*v0*v10 + 2*v0*v12 + 2*v0*v14 + 2*v0*v3 + 2*v0*v7 + 2*v1*v10 + 2*v1*v12 + 2*v1*v14 + 2*v1*v3 + 2*v1*v7 + 2*v10*v2 + 2*v10*v3 + 2*v10*v4 + 2*v12*v2 + 2*v12*v3 + 2*v12*v4 + 2*v14*v2 + 2*v14*v3 + 2*v14*v4 + 2*v2*v3 + 2*v2*v7 + 2*v3^2 + 2*v3*v4 + 2*v3*v7 + 2*v4*v7, -4*v0*v14 - 4*v1*v14 - 4*v14*v2 - 4*v14*v3 - 4*v14*v4,
    4*v0*v10 + 4*v1*v7 - 4*v3*v5, 4*v0*v12 + 4*v2*v7 - 4*v3*v6, -4*v0*v10 - 4*v0*v12 - 4*v0*v14 - 4*v0*v3 - 4*v0*v7, 4*v0*v14 - 4*v3*v8 + 4*v4*v7, 4*v1*v12 + 4*v10*v2 - 4*v3*v9,
    -4*v1*v10 - 4*v1*v12 - 4*v1*v14 - 4*v1*v3 - 4*v1*v7, 4*v1*v14 + 4*v10*v4 - 4*v11*v3, -4*v10*v2 - 4*v12*v2 - 4*v14*v2 - 4*v2*v3 - 4*v2*v7, 4*v12*v4 - 4*v13*v3 + 4*v14*v2, -4*v10*v4 - 4*v12*v4 - 4*v14*v4 - 4*v3*v4 - 4*v4*v7,
    2*v0*v11 + 2*v0*v13 + 2*v0*v14 + 2*v0*v4 + 2*v0*v8 + 2*v1*v11 + 2*v1*v13 + 2*v1*v14 + 2*v1*v4 + 2*v1*v8 + 2*v11*v2 + 2*v11*v3 + 2*v11*v4 + 2*v13*v2 + 2*v13*v3 + 2*v13*v4 + 2*v14*v2 + 2*v14*v3 + 2*v14*v4 + 2*v2*v4 + 2*v2*v8 + 2*v3*v4 + 2*v3*v8 + 2*v4^2 + 2*v4*v8, 4*v0*v11 + 4*v1*v8 - 4*v4*v5, 4*v0*v13 + 4*v2*v8 - 4*v4*v6, 4*v0*v14 + 4*v3*v8 - 4*v4*v7, -4*v0*v11 - 4*v0*v13 - 4*v0*v14 - 4*v0*v4 - 4*v0*v8,
    4*v1*v13 + 4*v11*v2 - 4*v4*v9, 4*v1*v14 - 4*v10*v4 + 4*v11*v3, -4*v1*v11 - 4*v1*v13 - 4*v1*v14 - 4*v1*v4 - 4*v1*v8, -4*v12*v4 + 4*v13*v3 + 4*v14*v2, -4*v11*v2 - 4*v13*v2 - 4*v14*v2 - 4*v2*v4 - 4*v2*v8,
    -4*v11*v3 - 4*v13*v3 - 4*v14*v3 - 4*v3*v4 - 4*v3*v8, 2*v0*v1 + 2*v0*v10 + 2*v0*v11 + 2*v0*v5 + 2*v0*v9 + 2*v1*v5 + 2*v1*v6 + 2*v1*v7 + 2*v1*v8 + 2*v10*v5 + 2*v10*v6 + 2*v10*v7 + 2*v10*v8 + 2*v11*v5 + 2*v11*v6 + 2*v11*v7 + 2*v11*v8 + 2*v5^2 + 2*v5*v6 + 2*v5*v7 + 2*v5*v8 + 2*v5*v9 + 2*v6*v9 + 2*v7*v9 + 2*v8*v9, -4*v0*v9 - 4*v5*v9 - 4*v6*v9 - 4*v7*v9 - 4*v8*v9, -4*v0*v10 - 4*v10*v5 - 4*v10*v6 - 4*v10*v7 - 4*v10*v8, -4*v0*v11 - 4*v11*v5 - 4*v11*v6 - 4*v11*v7 - 4*v11*v8,
    -4*v1*v6 - 4*v10*v6 - 4*v11*v6 - 4*v5*v6 - 4*v6*v9, -4*v1*v7 - 4*v10*v7 - 4*v11*v7 - 4*v5*v7 - 4*v7*v9, -4*v1*v8 - 4*v10*v8 - 4*v11*v8 - 4*v5*v8 - 4*v8*v9, 4*v10*v6 - 4*v12*v5 + 4*v7*v9, 4*v11*v6 - 4*v13*v5 + 4*v8*v9,
    4*v10*v8 + 4*v11*v7 - 4*v14*v5, 2*v0*v12 + 2*v0*v13 + 2*v0*v2 + 2*v0*v6 + 2*v0*v9 + 2*v12*v5 + 2*v12*v6 + 2*v12*v7 + 2*v12*v8 + 2*v13*v5 + 2*v13*v6 + 2*v13*v7 + 2*v13*v8 + 2*v2*v5 + 2*v2*v6 + 2*v2*v7 + 2*v2*v8 + 2*v5*v6 + 2*v5*v9 + 2*v6^2 + 2*v6*v7 + 2*v6*v8 + 2*v6*v9 + 2*v7*v9 + 2*v8*v9, -4*v0*v12 - 4*v12*v5 - 4*v12*v6 - 4*v12*v7 - 4*v12*v8, -4*v0*v13 - 4*v13*v5 - 4*v13*v6 - 4*v13*v7 - 4*v13*v8, -4*v12*v5 - 4*v13*v5 - 4*v2*v5 - 4*v5*v6 - 4*v5*v9,
    -4*v10*v6 + 4*v12*v5 + 4*v7*v9, -4*v11*v6 + 4*v13*v5 + 4*v8*v9, -4*v12*v7 - 4*v13*v7 - 4*v2*v7 - 4*v6*v7 - 4*v7*v9, -4*v12*v8 - 4*v13*v8 - 4*v2*v8 - 4*v6*v8 - 4*v8*v9, 4*v12*v8 + 4*v13*v7 - 4*v14*v6,
    2*v0*v10 + 2*v0*v12 + 2*v0*v14 + 2*v0*v3 + 2*v0*v7 + 2*v10*v5 + 2*v10*v6 + 2*v10*v7 + 2*v10*v8 + 2*v12*v5 + 2*v12*v6 + 2*v12*v7 + 2*v12*v8 + 2*v14*v5 + 2*v14*v6 + 2*v14*v7 + 2*v14*v8 + 2*v3*v5 + 2*v3*v6 + 2*v3*v7 + 2*v3*v8 + 2*v5*v7 + 2*v6*v7 + 2*v7^2 + 2*v7*v8, -4*v0*v14 - 4*v14*v5 - 4*v14*v6 - 4*v14*v7 - 4*v14*v8, 4*v10*v6 + 4*v12*v5 - 4*v7*v9, -4*v10*v5 - 4*v12*v5 - 4*v14*v5 - 4*v3*v5 - 4*v5*v7, 4*v10*v8 - 4*v11*v7 + 4*v14*v5,
    -4*v10*v6 - 4*v12*v6 - 4*v14*v6 - 4*v3*v6 - 4*v6*v7, 4*v12*v8 - 4*v13*v7 + 4*v14*v6, -4*v10*v8 - 4*v12*v8 - 4*v14*v8 - 4*v3*v8 - 4*v7*v8, 2*v0*v11 + 2*v0*v13 + 2*v0*v14 + 2*v0*v4 + 2*v0*v8 + 2*v11*v5 + 2*v11*v6 + 2*v11*v7 + 2*v11*v8 + 2*v13*v5 + 2*v13*v6 + 2*v13*v7 + 2*v13*v8 + 2*v14*v5 + 2*v14*v6 + 2*v14*v7 + 2*v14*v8 + 2*v4*v5 + 2*v4*v6 + 2*v4*v7 + 2*v4*v8 + 2*v5*v8 + 2*v6*v8 + 2*v7*v8 + 2*v8^2, 4*v11*v6 + 4*v13*v5 - 4*v8*v9,
    -4*v10*v8 + 4*v11*v7 + 4*v14*v5, -4*v11*v5 - 4*v13*v5 - 4*v14*v5 - 4*v4*v5 - 4*v5*v8, -4*v12*v8 + 4*v13*v7 + 4*v14*v6, -4*v11*v6 - 4*v13*v6 - 4*v14*v6 - 4*v4*v6 - 4*v6*v8, -4*v11*v7 - 4*v13*v7 - 4*v14*v7 - 4*v4*v7 - 4*v7*v8,
    2*v1*v12 + 2*v1*v13 + 2*v1*v2 + 2*v1*v6 + 2*v1*v9 + 2*v10*v12 + 2*v10*v13 + 2*v10*v2 + 2*v10*v6 + 2*v10*v9 + 2*v11*v12 + 2*v11*v13 + 2*v11*v2 + 2*v11*v6 + 2*v11*v9 + 2*v12*v5 + 2*v12*v9 + 2*v13*v5 + 2*v13*v9 + 2*v2*v5 + 2*v2*v9 + 2*v5*v6 + 2*v5*v9 + 2*v6*v9 + 2*v9^2, -4*v1*v12 - 4*v10*v12 - 4*v11*v12 - 4*v12*v5 - 4*v12*v9, -4*v1*v13 - 4*v10*v13 - 4*v11*v13 - 4*v13*v5 - 4*v13*v9, -4*v10*v12 - 4*v10*v13 - 4*v10*v2 - 4*v10*v6 - 4*v10*v9, -4*v11*v12 - 4*v11*v13 - 4*v11*v2 - 4*v11*v6 - 4*v11*v9,
    4*v10*v13 + 4*v11*v12 - 4*v14*v9, 2*v1*v10 + 2*v1*v12 + 2*v1*v14 + 2*v1*v3 + 2*v1*v7 + 2*v10^2 + 2*v10*v11 + 2*v10*v12 + 2*v10*v14 + 2*v10*v3 + 2*v10*v5 + 2*v10*v7 + 2*v10*v9 + 2*v11*v12 + 2*v11*v14 + 2*v11*v3 + 2*v11*v7 + 2*v12*v5 + 2*v12*v9 + 2*v14*v5 + 2*v14*v9 + 2*v3*v5 + 2*v3*v9 + 2*v5*v7 + 2*v7*v9, -4*v1*v14 - 4*v10*v14 - 4*v11*v14 - 4*v14*v5 - 4*v14*v9, -4*v10*v9 - 4*v12*v9 - 4*v14*v9 - 4*v3*v9 - 4*v7*v9, -4*v10*v13 + 4*v11*v12 + 4*v14*v9,
    -4*v10*v11 - 4*v11*v12 - 4*v11*v14 - 4*v11*v3 - 4*v11*v7, 2*v1*v11 + 2*v1*v13 + 2*v1*v14 + 2*v1*v4 + 2*v1*v8 + 2*v10*v11 + 2*v10*v13 + 2*v10*v14 + 2*v10*v4 + 2*v10*v8 + 2*v11^2 + 2*v11*v13 + 2*v11*v14 + 2*v11*v4 + 2*v11*v5 + 2*v11*v8 + 2*v11*v9 + 2*v13*v5 + 2*v13*v9 + 2*v14*v5 + 2*v14*v9 + 2*v4*v5 + 2*v4*v9 + 2*v5*v8 + 2*v8*v9, 4*v10*v13 - 4*v11*v12 + 4*v14*v9, -4*v11*v9 - 4*v13*v9 - 4*v14*v9 - 4*v4*v9 - 4*v8*v9, -4*v10*v11 - 4*v10*v13 - 4*v10*v14 - 4*v10*v4 - 4*v10*v8,
    2*v10*v12 + 2*v10*v13 + 2*v10*v2 + 2*v10*v6 + 2*v10*v9 + 2*v12^2 + 2*v12*v13 + 2*v12*v14 + 2*v12*v2 + 2*v12*v3 + 2*v12*v6 + 2*v12*v7 + 2*v12*v9 + 2*v13*v14 + 2*v13*v3 + 2*v13*v7 + 2*v14*v2 + 2*v14*v6 + 2*v14*v9 + 2*v2*v3 + 2*v2*v7 + 2*v3*v6 + 2*v3*v9 + 2*v6*v7 + 2*v7*v9, -4*v12*v14 - 4*v13*v14 - 4*v14*v2 - 4*v14*v6 - 4*v14*v9, -4*v10*v13 - 4*v12*v13 - 4*v13*v14 - 4*v13*v3 - 4*v13*v7, 2*v11*v12 + 2*v11*v13 + 2*v11*v2 + 2*v11*v6 + 2*v11*v9 + 2*v12*v13 + 2*v12*v14 + 2*v12*v4 + 2*v12*v8 + 2*v13^2 + 2*v13*v14 + 2*v13*v2 + 2*v13*v4 + 2*v13*v6 + 2*v13*v8 + 2*v13*v9 + 2*v14*v2 + 2*v14*v6 + 2*v14*v9 + 2*v2*v4 + 2*v2*v8 + 2*v4*v6 + 2*v4*v9 + 2*v6*v8 + 2*v8*v9, -4*v11*v12 - 4*v12*v13 - 4*v12*v14 - 4*v12*v4 - 4*v12*v8,
    2*v10*v11 + 2*v10*v13 + 2*v10*v14 + 2*v10*v4 + 2*v10*v8 + 2*v11*v12 + 2*v11*v14 + 2*v11*v3 + 2*v11*v7 + 2*v12*v13 + 2*v12*v14 + 2*v12*v4 + 2*v12*v8 + 2*v13*v14 + 2*v13*v3 + 2*v13*v7 + 2*v14^2 + 2*v14*v3 + 2*v14*v4 + 2*v14*v7 + 2*v14*v8 + 2*v3*v4 + 2*v3*v8 + 2*v4*v7 + 2*v7*v8]

theorem tensor_ok (X : Config 2 6) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : ℤ) :
    Valid (point X) (tensor v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14) := by
  unfold Valid
  simp only [dot,point,tensor]
  push_cast
  let f : Edge 6 → ℝ := fun e =>
    if e.val = (0,1) then v0 else
    if e.val = (0,2) then v1 else
    if e.val = (0,3) then v2 else
    if e.val = (0,4) then v3 else
    if e.val = (0,5) then v4 else
    if e.val = (1,2) then v5 else
    if e.val = (1,3) then v6 else
    if e.val = (1,4) then v7 else
    if e.val = (1,5) then v8 else
    if e.val = (2,3) then v9 else
    if e.val = (2,4) then v10 else
    if e.val = (2,5) then v11 else
    if e.val = (3,4) then v12 else
    if e.val = (3,5) then v13 else v14
  have h := traceless_tensor_gram_psd_dim2 X f
  simp [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Tensor_allEdges, Finset.sum_insert,edge_inner_eq_sqDist,edgeSqDist, Finset.mem_insert, Subtype.ext_iff] at h
  norm_num [f,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Tensor_selfDist,Six.sym X 0 1,Six.sym X 0 2,Six.sym X 0 3,Six.sym X 0 4,Six.sym X 0 5,Six.sym X 1 2,Six.sym X 1 3,Six.sym X 1 4,Six.sym X 1 5,Six.sym X 2 3,Six.sym X 2 4,Six.sym X 2 5,Six.sym X 3 4,Six.sym X 3 5,Six.sym X 4 5] at h
  convert h using 1
  ring

end
end MorseAnd2DLJ.Six.Replay
