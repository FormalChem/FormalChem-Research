module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Shape

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Pilot
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem pairs4 : unorderedPairs 4 = {(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)} := by
  decide +kernel

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_allEdges : (Finset.univ : Finset (Edge 4)) =
    {⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,
     ⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩} := by
  decide +kernel

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_selfDist (X : Config 2 4) (i : Fin 4) : sqDist X i i = 0 := by
  simp [sqDist]
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_flip01 (X : Config 2 4) : sqDist X 1 0 = sqDist X 0 1 := by
  simp [sqDist,Fin.sum_univ_two]; ring
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_flip02 (X : Config 2 4) : sqDist X 2 0 = sqDist X 0 2 := by
  simp [sqDist,Fin.sum_univ_two]; ring
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_flip03 (X : Config 2 4) : sqDist X 3 0 = sqDist X 0 3 := by
  simp [sqDist,Fin.sum_univ_two]; ring
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_flip12 (X : Config 2 4) : sqDist X 2 1 = sqDist X 1 2 := by
  simp [sqDist,Fin.sum_univ_two]; ring
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_flip13 (X : Config 2 4) : sqDist X 3 1 = sqDist X 1 3 := by
  simp [sqDist,Fin.sum_univ_two]; ring
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_flip23 (X : Config 2 4) : sqDist X 3 2 = sqDist X 2 3 := by
  simp [sqDist,Fin.sum_univ_two]; ring

def tensor (v0 v1 v2 v3 v4 v5 : ℤ) : Row :=
  [0, 0, 0, 0, 0, 0, 0, 2*v0*v0 + 2*v0*v1 + 2*v0*v2 + 2*v0*v3 + 2*v0*v4 + 2*v1*v3 + 2*v1*v4 + 2*v2*v3 + 2*v2*v4, (-4)*v0*v3 + (-4)*v1*v3 + (-4)*v2*v3, (-4)*v0*v4 + (-4)*v1*v4 + (-4)*v2*v4, (-4)*v0*v1 + (-4)*v1*v3 + (-4)*v1*v4, (-4)*v0*v2 + (-4)*v2*v3 + (-4)*v2*v4, (-4)*v0*v5 + 4*v1*v4 + 4*v2*v3, 2*v0*v1 + 2*v0*v3 + 2*v0*v5 + 2*v1*v1 + 2*v1*v2 + 2*v1*v3 + 2*v1*v5 + 2*v2*v3 + 2*v2*v5, (-4)*v0*v5 + (-4)*v1*v5 + (-4)*v2*v5, (-4)*v0*v1 + (-4)*v0*v3 + (-4)*v0*v5, 4*v0*v5 + (-4)*v1*v4 + 4*v2*v3, (-4)*v1*v2 + (-4)*v2*v3 + (-4)*v2*v5, 2*v0*v2 + 2*v0*v4 + 2*v0*v5 + 2*v1*v2 + 2*v1*v4 + 2*v1*v5 + 2*v2*v2 + 2*v2*v4 + 2*v2*v5, 4*v0*v5 + 4*v1*v4 + (-4)*v2*v3, (-4)*v0*v2 + (-4)*v0*v4 + (-4)*v0*v5, (-4)*v1*v2 + (-4)*v1*v4 + (-4)*v1*v5, 2*v0*v1 + 2*v0*v3 + 2*v0*v5 + 2*v1*v3 + 2*v1*v4 + 2*v3*v3 + 2*v3*v4 + 2*v3*v5 + 2*v4*v5, (-4)*v0*v5 + (-4)*v3*v5 + (-4)*v4*v5, (-4)*v1*v4 + (-4)*v3*v4 + (-4)*v4*v5, 2*v0*v2 + 2*v0*v4 + 2*v0*v5 + 2*v2*v3 + 2*v2*v4 + 2*v3*v4 + 2*v3*v5 + 2*v4*v4 + 2*v4*v5, (-4)*v2*v3 + (-4)*v3*v4 + (-4)*v3*v5, 2*v1*v2 + 2*v1*v4 + 2*v1*v5 + 2*v2*v3 + 2*v2*v5 + 2*v3*v4 + 2*v3*v5 + 2*v4*v5 + 2*v5*v5]

theorem tensor_ok (X : Config 2 4) (v0 v1 v2 v3 v4 v5 : ℤ) : Valid (point X) (tensor v0 v1 v2 v3 v4 v5) := by
  unfold Valid
  simp only [dot,point,tensor]
  push_cast
  let f : Edge 4 → ℝ := fun e => if e.val = (0,1) then v0 else if e.val = (0,2) then v1 else if e.val = (0,3) then v2 else if e.val = (1,2) then v3 else if e.val = (1,3) then v4 else v5
  have h := traceless_tensor_gram_psd_dim2 X f
  simp [_ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_allEdges, Finset.sum_insert,edge_inner_eq_sqDist,edgeSqDist, Finset.mem_insert, Subtype.ext_iff] at h
  norm_num [f,_ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_selfDist,_ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_flip01,_ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_flip02,_ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_flip03,_ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_flip12,_ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_flip13,_ljp_Conjectures_MorseAnd2DLJ_LJ4Cones_flip23] at h
  convert h using 1
  ring

def center (v0 v1 v2 v3 : ℤ) : Row :=
  [8*v0*v0 + 16*v0*v1 + 16*v0*v2 + 16*v0*v3 + 8*v1*v1 + 16*v1*v2 + 16*v1*v3 + 8*v2*v2 + 16*v2*v3 + 8*v3*v3, 6*v0*v0 + (-20)*v0*v1 + 4*v0*v2 + 4*v0*v3 + 6*v1*v1 + 4*v1*v2 + 4*v1*v3 + (-2)*v2*v2 + (-4)*v2*v3 + (-2)*v3*v3, 6*v0*v0 + 4*v0*v1 + (-20)*v0*v2 + 4*v0*v3 + (-2)*v1*v1 + 4*v1*v2 + (-4)*v1*v3 + 6*v2*v2 + 4*v2*v3 + (-2)*v3*v3, 6*v0*v0 + 4*v0*v1 + 4*v0*v2 + (-20)*v0*v3 + (-2)*v1*v1 + (-4)*v1*v2 + 4*v1*v3 + (-2)*v2*v2 + 4*v2*v3 + 6*v3*v3, (-2)*v0*v0 + 4*v0*v1 + 4*v0*v2 + (-4)*v0*v3 + 6*v1*v1 + (-20)*v1*v2 + 4*v1*v3 + 6*v2*v2 + 4*v2*v3 + (-2)*v3*v3, (-2)*v0*v0 + 4*v0*v1 + (-4)*v0*v2 + 4*v0*v3 + 6*v1*v1 + 4*v1*v2 + (-20)*v1*v3 + (-2)*v2*v2 + 4*v2*v3 + 6*v3*v3, (-2)*v0*v0 + (-4)*v0*v1 + 4*v0*v2 + 4*v0*v3 + (-2)*v1*v1 + 4*v1*v2 + 4*v1*v3 + 6*v2*v2 + (-20)*v2*v3 + 6*v3*v3]

theorem center_ok (X : Config 2 4) (v0 v1 v2 v3 : ℤ) : Valid (point X) (center v0 v1 v2 v3) := by
  unfold Valid
  simp only [dot,point,center]
  push_cast
  simp only [sqDist,Fin.sum_univ_two]
  convert add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg ((v0:ℝ) + (v1:ℝ) + (v2:ℝ) + (v3:ℝ)))) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (add_nonneg (sq_nonneg ((4*(v0:ℝ)-((v0:ℝ) + (v1:ℝ) + (v2:ℝ) + (v3:ℝ)))*X 0 0 + (4*(v1:ℝ)-((v0:ℝ) + (v1:ℝ) + (v2:ℝ) + (v3:ℝ)))*X 1 0 + (4*(v2:ℝ)-((v0:ℝ) + (v1:ℝ) + (v2:ℝ) + (v3:ℝ)))*X 2 0 + (4*(v3:ℝ)-((v0:ℝ) + (v1:ℝ) + (v2:ℝ) + (v3:ℝ)))*X 3 0)) (sq_nonneg ((4*(v0:ℝ)-((v0:ℝ) + (v1:ℝ) + (v2:ℝ) + (v3:ℝ)))*X 0 1 + (4*(v1:ℝ)-((v0:ℝ) + (v1:ℝ) + (v2:ℝ) + (v3:ℝ)))*X 1 1 + (4*(v2:ℝ)-((v0:ℝ) + (v1:ℝ) + (v2:ℝ) + (v3:ℝ)))*X 2 1 + (4*(v3:ℝ)-((v0:ℝ) + (v1:ℝ) + (v2:ℝ) + (v3:ℝ)))*X 3 1)))) using 1
  ring

def shor (v0 v1 v2 v3 v4 v5 v6 : ℤ) : Row :=
  [1*v0*v0, 2*v0*v1, 2*v0*v2, 2*v0*v3, 2*v0*v4, 2*v0*v5, 2*v0*v6, 1*v1*v1, 2*v1*v2, 2*v1*v3, 2*v1*v4, 2*v1*v5, 2*v1*v6, 1*v2*v2, 2*v2*v3, 2*v2*v4, 2*v2*v5, 2*v2*v6, 1*v3*v3, 2*v3*v4, 2*v3*v5, 2*v3*v6, 1*v4*v4, 2*v4*v5, 2*v4*v6, 1*v5*v5, 2*v5*v6, 1*v6*v6]

theorem shor_ok (X : Config 2 4) (v0 v1 v2 v3 v4 v5 v6 : ℤ) : Valid (point X) (shor v0 v1 v2 v3 v4 v5 v6) := by
  unfold Valid
  simp only [dot,point,shor]
  push_cast
  convert sq_nonneg ((v0:ℝ)*1 + (v1:ℝ)*(sqDist X 0 1) + (v2:ℝ)*(sqDist X 0 2) + (v3:ℝ)*(sqDist X 0 3) + (v4:ℝ)*(sqDist X 1 2) + (v5:ℝ)*(sqDist X 1 3) + (v6:ℝ)*(sqDist X 2 3)) using 1
  ring

end
end MorseAnd2DLJ.Pilot
