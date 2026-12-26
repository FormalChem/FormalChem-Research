module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Rows

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Five.Replay
open Pilot
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Tensor_allEdges : (Finset.univ : Finset (Edge 5)) =
    {⟨(0,1),by decide⟩, ⟨(0,2),by decide⟩, ⟨(0,3),by decide⟩, ⟨(0,4),by decide⟩, ⟨(1,2),by decide⟩, ⟨(1,3),by decide⟩, ⟨(1,4),by decide⟩, ⟨(2,3),by decide⟩, ⟨(2,4),by decide⟩, ⟨(3,4),by decide⟩} := by decide +kernel

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Tensor_selfDist (X : Config 2 5) (i : Fin 5) : sqDist X i i = 0 := by
  simp [sqDist]

-- Gram form of the traceless direction tensors.
def tensor (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ℤ) : Row :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (2)*v0*v0 + (2)*v0*v1 + (2)*v0*v2 + (2)*v0*v3 + (2)*v0*v4 + (2)*v0*v5 + (2)*v0*v6 + (2)*v1*v4 + (2)*v1*v5 + (2)*v1*v6 + (2)*v2*v4 + (2)*v2*v5 + (2)*v2*v6 + (2)*v3*v4 + (2)*v3*v5 + (2)*v3*v6, (-4)*v0*v4 + (-4)*v1*v4 + (-4)*v2*v4 + (-4)*v3*v4, (-4)*v0*v5 + (-4)*v1*v5 + (-4)*v2*v5 + (-4)*v3*v5, (-4)*v0*v6 + (-4)*v1*v6 + (-4)*v2*v6 + (-4)*v3*v6, (-4)*v0*v1 + (-4)*v1*v4 + (-4)*v1*v5 + (-4)*v1*v6, (-4)*v0*v2 + (-4)*v2*v4 + (-4)*v2*v5 + (-4)*v2*v6, (-4)*v0*v3 + (-4)*v3*v4 + (-4)*v3*v5 + (-4)*v3*v6, (-4)*v0*v7 + (4)*v1*v5 + (4)*v2*v4, (-4)*v0*v8 + (4)*v1*v6 + (4)*v3*v4, (-4)*v0*v9 + (4)*v2*v6 + (4)*v3*v5, (2)*v0*v1 + (2)*v0*v4 + (2)*v0*v7 + (2)*v0*v8 + (2)*v1*v1 + (2)*v1*v2 + (2)*v1*v3 + (2)*v1*v4 + (2)*v1*v7 + (2)*v1*v8 + (2)*v2*v4 + (2)*v2*v7 + (2)*v2*v8 + (2)*v3*v4 + (2)*v3*v7 + (2)*v3*v8, (-4)*v0*v7 + (-4)*v1*v7 + (-4)*v2*v7 + (-4)*v3*v7, (-4)*v0*v8 + (-4)*v1*v8 + (-4)*v2*v8 + (-4)*v3*v8, (-4)*v0*v1 + (-4)*v0*v4 + (-4)*v0*v7 + (-4)*v0*v8, (4)*v0*v7 + (-4)*v1*v5 + (4)*v2*v4, (4)*v0*v8 + (-4)*v1*v6 + (4)*v3*v4, (-4)*v1*v2 + (-4)*v2*v4 + (-4)*v2*v7 + (-4)*v2*v8, (-4)*v1*v3 + (-4)*v3*v4 + (-4)*v3*v7 + (-4)*v3*v8, (-4)*v1*v9 + (4)*v2*v8 + (4)*v3*v7, (2)*v0*v2 + (2)*v0*v5 + (2)*v0*v7 + (2)*v0*v9 + (2)*v1*v2 + (2)*v1*v5 + (2)*v1*v7 + (2)*v1*v9 + (2)*v2*v2 + (2)*v2*v3 + (2)*v2*v5 + (2)*v2*v7 + (2)*v2*v9 + (2)*v3*v5 + (2)*v3*v7 + (2)*v3*v9, (-4)*v0*v9 + (-4)*v1*v9 + (-4)*v2*v9 + (-4)*v3*v9, (4)*v0*v7 + (4)*v1*v5 + (-4)*v2*v4, (-4)*v0*v2 + (-4)*v0*v5 + (-4)*v0*v7 + (-4)*v0*v9, (4)*v0*v9 + (-4)*v2*v6 + (4)*v3*v5, (-4)*v1*v2 + (-4)*v1*v5 + (-4)*v1*v7 + (-4)*v1*v9, (4)*v1*v9 + (-4)*v2*v8 + (4)*v3*v7, (-4)*v2*v3 + (-4)*v3*v5 + (-4)*v3*v7 + (-4)*v3*v9, (2)*v0*v3 + (2)*v0*v6 + (2)*v0*v8 + (2)*v0*v9 + (2)*v1*v3 + (2)*v1*v6 + (2)*v1*v8 + (2)*v1*v9 + (2)*v2*v3 + (2)*v2*v6 + (2)*v2*v8 + (2)*v2*v9 + (2)*v3*v3 + (2)*v3*v6 + (2)*v3*v8 + (2)*v3*v9, (4)*v0*v8 + (4)*v1*v6 + (-4)*v3*v4, (4)*v0*v9 + (4)*v2*v6 + (-4)*v3*v5, (-4)*v0*v3 + (-4)*v0*v6 + (-4)*v0*v8 + (-4)*v0*v9, (4)*v1*v9 + (4)*v2*v8 + (-4)*v3*v7, (-4)*v1*v3 + (-4)*v1*v6 + (-4)*v1*v8 + (-4)*v1*v9, (-4)*v2*v3 + (-4)*v2*v6 + (-4)*v2*v8 + (-4)*v2*v9, (2)*v0*v1 + (2)*v0*v4 + (2)*v0*v7 + (2)*v0*v8 + (2)*v1*v4 + (2)*v1*v5 + (2)*v1*v6 + (2)*v4*v4 + (2)*v4*v5 + (2)*v4*v6 + (2)*v4*v7 + (2)*v4*v8 + (2)*v5*v7 + (2)*v5*v8 + (2)*v6*v7 + (2)*v6*v8, (-4)*v0*v7 + (-4)*v4*v7 + (-4)*v5*v7 + (-4)*v6*v7, (-4)*v0*v8 + (-4)*v4*v8 + (-4)*v5*v8 + (-4)*v6*v8, (-4)*v1*v5 + (-4)*v4*v5 + (-4)*v5*v7 + (-4)*v5*v8, (-4)*v1*v6 + (-4)*v4*v6 + (-4)*v6*v7 + (-4)*v6*v8, (-4)*v4*v9 + (4)*v5*v8 + (4)*v6*v7, (2)*v0*v2 + (2)*v0*v5 + (2)*v0*v7 + (2)*v0*v9 + (2)*v2*v4 + (2)*v2*v5 + (2)*v2*v6 + (2)*v4*v5 + (2)*v4*v7 + (2)*v4*v9 + (2)*v5*v5 + (2)*v5*v6 + (2)*v5*v7 + (2)*v5*v9 + (2)*v6*v7 + (2)*v6*v9, (-4)*v0*v9 + (-4)*v4*v9 + (-4)*v5*v9 + (-4)*v6*v9, (-4)*v2*v4 + (-4)*v4*v5 + (-4)*v4*v7 + (-4)*v4*v9, (4)*v4*v9 + (-4)*v5*v8 + (4)*v6*v7, (-4)*v2*v6 + (-4)*v5*v6 + (-4)*v6*v7 + (-4)*v6*v9, (2)*v0*v3 + (2)*v0*v6 + (2)*v0*v8 + (2)*v0*v9 + (2)*v3*v4 + (2)*v3*v5 + (2)*v3*v6 + (2)*v4*v6 + (2)*v4*v8 + (2)*v4*v9 + (2)*v5*v6 + (2)*v5*v8 + (2)*v5*v9 + (2)*v6*v6 + (2)*v6*v8 + (2)*v6*v9, (4)*v4*v9 + (4)*v5*v8 + (-4)*v6*v7, (-4)*v3*v4 + (-4)*v4*v6 + (-4)*v4*v8 + (-4)*v4*v9, (-4)*v3*v5 + (-4)*v5*v6 + (-4)*v5*v8 + (-4)*v5*v9, (2)*v1*v2 + (2)*v1*v5 + (2)*v1*v7 + (2)*v1*v9 + (2)*v2*v4 + (2)*v2*v7 + (2)*v2*v8 + (2)*v4*v5 + (2)*v4*v7 + (2)*v4*v9 + (2)*v5*v7 + (2)*v5*v8 + (2)*v7*v7 + (2)*v7*v8 + (2)*v7*v9 + (2)*v8*v9, (-4)*v1*v9 + (-4)*v4*v9 + (-4)*v7*v9 + (-4)*v8*v9, (-4)*v2*v8 + (-4)*v5*v8 + (-4)*v7*v8 + (-4)*v8*v9, (2)*v1*v3 + (2)*v1*v6 + (2)*v1*v8 + (2)*v1*v9 + (2)*v3*v4 + (2)*v3*v7 + (2)*v3*v8 + (2)*v4*v6 + (2)*v4*v8 + (2)*v4*v9 + (2)*v6*v7 + (2)*v6*v8 + (2)*v7*v8 + (2)*v7*v9 + (2)*v8*v8 + (2)*v8*v9, (-4)*v3*v7 + (-4)*v6*v7 + (-4)*v7*v8 + (-4)*v7*v9, (2)*v2*v3 + (2)*v2*v6 + (2)*v2*v8 + (2)*v2*v9 + (2)*v3*v5 + (2)*v3*v7 + (2)*v3*v9 + (2)*v5*v6 + (2)*v5*v8 + (2)*v5*v9 + (2)*v6*v7 + (2)*v6*v9 + (2)*v7*v8 + (2)*v7*v9 + (2)*v8*v9 + (2)*v9*v9]

theorem tensor_ok (X : Config 2 5) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ℤ) :
    Valid (point X) (tensor v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) := by
  unfold Valid
  simp only [dot,point,tensor]
  push_cast
  let f : Edge 5 → ℝ := fun e => if e.val = (0,1) then v0 else if e.val = (0,2) then v1 else if e.val = (0,3) then v2 else if e.val = (0,4) then v3 else if e.val = (1,2) then v4 else if e.val = (1,3) then v5 else if e.val = (1,4) then v6 else if e.val = (2,3) then v7 else if e.val = (2,4) then v8 else v9
  have h := traceless_tensor_gram_psd_dim2 X f
  simp [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Tensor_allEdges, Finset.sum_insert,edge_inner_eq_sqDist,edgeSqDist, Finset.mem_insert, Subtype.ext_iff] at h
  norm_num [f,_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Tensor_selfDist,Five.sym X 0 1, Five.sym X 0 2, Five.sym X 0 3, Five.sym X 0 4, Five.sym X 1 2, Five.sym X 1 3, Five.sym X 1 4, Five.sym X 2 3, Five.sym X 2 4, Five.sym X 3 4] at h
  convert h using 1
  ring

end
end MorseAnd2DLJ.Five.Replay
