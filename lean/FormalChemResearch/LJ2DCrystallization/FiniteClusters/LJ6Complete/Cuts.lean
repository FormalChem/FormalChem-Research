module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Candidate

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Five (loss loss_nonneg)

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Cuts_affine {x : ℝ} (h : loss x < 686/1000) :
    x ≤ 1045/1000 + 115/100*loss x := by
  apply Five.affine
  by_contra! l
  have b := ljPair_strictMonoOn (show (1:ℝ) ≤ 9/5 by norm_num) (show 1 ≤ x by linarith) l
  unfold loss at h
  linarith [show -(314:ℝ)/1000 ≤ ljPair (9/5) by norm_num [ljPair]]

-- The sum of the four sides dominates the two diagonals.
theorem crossing (X : Config 2 6) (a b c d : Fin 6)
    (x : 268/100 ≤ sqDist X a b) (y : 268/100 ≤ sqDist X c d) :
    686/1000 ≤ loss (sqDist X a c)+loss (sqDist X a d)+loss (sqDist X b c)+loss (sqDist X b d) := by
  have e : sqDist X a b + sqDist X c d ≤
      sqDist X a c + sqDist X a d + sqDist X b c + sqDist X b d := by
    simp only [sqDist,Fin.sum_univ_two]
    linarith [sq_nonneg (X a 0+X b 0-X c 0-X d 0),sq_nonneg (X a 1+X b 1-X c 1-X d 1)]
  by_contra! t
  have p0 := loss_nonneg (sqDist X a c)
  have p1 := loss_nonneg (sqDist X a d)
  have p2 := loss_nonneg (sqDist X b c)
  have p3 := loss_nonneg (sqDist X b d)
  have u0 := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Cuts_affine (x:=sqDist X a c) (by linarith)
  have u1 := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Cuts_affine (x:=sqDist X a d) (by linarith)
  have u2 := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Cuts_affine (x:=sqDist X b c) (by linarith)
  have u3 := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Cuts_affine (x:=sqDist X b d) (by linarith)
  linarith

-- A triangle of weak edges and two further separated vertices.
theorem triangle (X : Config 2 6) (a b c d e : Fin 6)
    (x : 268/100 ≤ sqDist X a b) (y : 268/100 ≤ sqDist X a c) (z : 268/100 ≤ sqDist X b c)
    (w : 8/10 ≤ sqDist X d e) :
    25/100 ≤ loss (sqDist X a d)+loss (sqDist X a e)+loss (sqDist X b d)+
      loss (sqDist X b e)+loss (sqDist X c d)+loss (sqDist X c e) := by
  have l : 4*(sqDist X a b + sqDist X a c + sqDist X b c) + 9*sqDist X d e ≤
      6*(sqDist X a d+sqDist X a e+sqDist X b d+sqDist X b e+sqDist X c d+sqDist X c e) := by
    simp only [sqDist,Fin.sum_univ_two]
    linarith [sq_nonneg (2*(X a 0+X b 0+X c 0)-3*(X d 0+X e 0)),
      sq_nonneg (2*(X a 1+X b 1+X c 1)-3*(X d 1+X e 1))]
  by_contra! t
  have p0 := loss_nonneg (sqDist X a d)
  have p1 := loss_nonneg (sqDist X a e)
  have p2 := loss_nonneg (sqDist X b d)
  have p3 := loss_nonneg (sqDist X b e)
  have p4 := loss_nonneg (sqDist X c d)
  have p5 := loss_nonneg (sqDist X c e)
  have u0 := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Cuts_affine (x:=sqDist X a d) (by linarith)
  have u1 := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Cuts_affine (x:=sqDist X a e) (by linarith)
  have u2 := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Cuts_affine (x:=sqDist X b d) (by linarith)
  have u3 := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Cuts_affine (x:=sqDist X b e) (by linarith)
  have u4 := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Cuts_affine (x:=sqDist X c d) (by linarith)
  have u5 := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Cuts_affine (x:=sqDist X c e) (by linarith)
  linarith

end
end MorseAnd2DLJ.Six
