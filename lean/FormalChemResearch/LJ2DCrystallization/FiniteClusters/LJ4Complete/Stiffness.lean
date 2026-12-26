module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete.Rhombus

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel GeneralRigidityUniqueness Matrix
namespace MorseAnd2DLJ.Slice
open Rhombus
noncomputable section

def proj (X D : Config 2 4) (i j : Fin 4) :=
  (X i 0-X j 0)*(D i 0-D j 0) + (X i 1-X j 1)*(D i 1-D j 1)

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Stiffness_algebra (u v A B P T W V : ℝ) (hu : 1/2 ≤ u^2) (hv : 1/5 ≤ v^2)
    (rot : u*T = v*P) :
    ((A^2+B^2+P^2+T^2)/2+(W^2+V^2)/4)/2 ≤
      (u*A+v*B)^2+(u*P+v*T)^2+u^2*W^2+v^2*V^2+4*v^2*B^2 := by
  have h : (u*T-v*P)^2 = 0 := by rw [rot]; ring
  have a (x : ℝ) := mul_le_mul_of_nonneg_right hu (sq_nonneg x)
  have b (x : ℝ) := mul_le_mul_of_nonneg_right hv (sq_nonneg x)
  linarith only [h,sq_nonneg (u*A+2*v*B),a A,b B,a P,b P,a T,b T,a W,b V,
    sq_nonneg B,sq_nonneg P,sq_nonneg T,sq_nonneg W,sq_nonneg V]

set_option maxHeartbeats 4000000 in
theorem stiffness (D : Points 2 4) {a b : ℝ} (ha : 2 ≤ a) (hb : 4/5 ≤ b)
    (hs : rigidSlice (diamond a b) D) :
    let p := proj (diamond a b) D
    frobSq D / 2 ≤ p 0 2 ^ 2 + p 0 3 ^ 2 + p 1 2 ^ 2 + p 1 3 ^ 2 + p 2 3 ^ 2 := by
  let u := Real.sqrt a/2
  let v := Real.sqrt b/2
  let A := D 0 0-D 1 0
  let B := D 2 1-D 3 1
  let P := D 2 0-D 3 0
  let T := D 0 1-D 1 1
  let W := D 0 0+D 1 0-D 2 0-D 3 0
  let V := D 0 1+D 1 1-D 2 1-D 3 1
  have hu : 1/2 ≤ u^2 := by unfold u; linarith [Real.sq_sqrt (show 0 ≤ a by linarith)]
  have hv : 1/5 ≤ v^2 := by unfold v; linarith [Real.sq_sqrt (show 0 ≤ b by linarith)]
  have rot : u*T = v*P := by
    have t := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hs.2
    change (∑ i, D i 1 * diamond a b i 0) = ∑ i, D i 0 * diamond a b i 1 at t
    norm_num [diamond,Fin.sum_univ_succ] at t
    unfold u v T P
    linarith
  have f : frobSq D = (A^2+B^2+P^2+T^2)/2+(W^2+V^2)/4 := by
    have h0 := congrArg (fun x : ℝ => x^2) (hs.1 0)
    have h1 := congrArg (fun x : ℝ => x^2) (hs.1 1)
    norm_num [frobSq,A,B,P,T,W,V,Fin.sum_univ_succ] at h0 h1 ⊢
    linarith only [congrArg (fun x : ℝ => x^2) h0,congrArg (fun x : ℝ => x^2) h1]
  rw [f]
  refine (_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Stiffness_algebra u v A B P T W V hu hv rot).trans_eq ?_
  norm_num [proj,diamond,u,v,A,B,P,T,W,V]
  ring

theorem edgeBound (D : Points 2 4) (i j : Fin 4) (hij : i ≠ j) :
    sqDist D i j ≤ 2 * frobSq D := by
  let r := fun k => ∑ l, D k l ^ 2
  have le : ∑ k ∈ ({i,j} : Finset (Fin 4)), r k ≤ frobSq D :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp [r,hij,Fin.sum_univ_two] at le
  simp only [sqDist,Fin.sum_univ_two]
  linarith only [le,sq_nonneg (D i 0+D j 0),sq_nonneg (D i 1+D j 1)]
end
end MorseAnd2DLJ.Slice
