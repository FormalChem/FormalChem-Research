module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Stiffness

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Five
noncomputable section
open Slice Curvature
abbrev reference : Points 2 5 := trapezoid
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_subval (Z : Points 2 5) (i : Fin 5) (j : Fin 2) :
    (Z-reference) i j = Z i j - trapezoid i j := rfl

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_edgeBound (D : Points 2 5) (i j : Fin 5) (hij : i ≠ j) :
    sqDist D i j ≤ 2 * frobSq D := by
  let r := fun k => ∑ l, D k l ^ 2
  have le : ∑ k ∈ ({i,j} : Finset (Fin 5)), r k ≤ frobSq D :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp [r,hij,Fin.sum_univ_two] at le
  simp only [sqDist,Fin.sum_univ_two]
  linarith only [le,sq_nonneg (D i 0+D j 0),sq_nonneg (D i 1+D j 1)]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_cs (Y D : Config 2 5) (i j : Fin 5) :
    (projection Y D i j)^2 ≤ sqDist Y i j * sqDist D i j := by
  simp only [sqDist,projection,Fin.sum_univ_two]
  linarith only [sq_nonneg ((Y i 0-Y j 0)*(D i 1-D j 1)-(Y i 1-Y j 1)*(D i 0-D j 0))]

def segment (Y D : Config 2 5) (t : ℝ) : Config 2 5 := fun i j => Y i j + t*D i j

def sumAlong (f : ℝ → ℝ → ℝ → ℝ → ℝ) (Y D : Config 2 5) (t : ℝ) :=
  ∑ e ∈ unorderedPairs 5, f (sqDist Y e.1 e.2) (projection Y D e.1 e.2) (sqDist D e.1 e.2) t

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_path (Y D : Config 2 5) (i j : Fin 5) (t : ℝ) :
    sqDist (segment Y D t) i j = q (sqDist Y i j) (projection Y D i j) (sqDist D i j) t := by
  simp only [sqDist,projection,segment,q,Fin.sum_univ_two]
  ring

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_shortEdge {Z : Points 2 5} (near : frobSq (Z-reference) ≤ (85/1000)^2)
    (D : Points 2 5) (i j : Fin 5) (ne : i ≠ j)
    (b : sqDist Z i j ∈ Set.Icc (96/100:ℝ) (1024/1000)) :
    0 < sqDist Z i j ∧ 312/10*(projection trapezoid D i j)^2-31/10*sqDist D i j ≤
      hess (sqDist Z i j) (projection Z D i j) (sqDist D i j) 0 := by
  have lo := b.1
  have hi := b.2
  have hx : 0 < sqDist Z i j := by linarith
  refine ⟨hx,?_⟩
  have h : 13 ≤ 42/(sqDist Z i j)^8-24/(sqDist Z i j)^5 := by
    field_simp
    linarith [pow_le_pow_left₀ hx.le hi 8,pow_le_pow_left₀ hx.le hi 3]
  have u : -95/100 ≤ g (sqDist Z i j) := by
    unfold g
    field_simp
    linarith [pow_le_pow_left₀ (by norm_num) lo 7,pow_le_pow_left₀ (by norm_num) lo 3]
  have hd : 0 ≤ sqDist D i j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have m : (projection Z D i j-projection trapezoid D i j)^2 ≤ 2*(85/1000)^2*sqDist D i j := by
    rw [show projection Z D i j-projection trapezoid D i j =
      projection (Z-reference) D i j by simp only [projection,_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_subval]; ring]
    exact (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_cs _ _ _ _).trans (mul_le_mul_of_nonneg_right (by
      linarith [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_edgeBound (Z-reference) i j ne]) hd)
  simp only [hess,q,mul_zero,zero_mul,show (0:ℝ)^2 = 0 by norm_num,add_zero]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (2*projection Z D i j)),
    mul_le_mul_of_nonneg_right u hd,m,hd,sq_nonneg (5*projection Z D i j-3*projection trapezoid D i j),
    sq_nonneg (projection trapezoid D i j),sq_nonneg (projection Z D i j)]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_longEdgeH {Z : Points 2 5}
    (D : Points 2 5) (i j : Fin 5) (lo : 266/100 ≤ sqDist Z i j) :
    0 < sqDist Z i j ∧ -31/10*sqDist D i j ≤
      hess (sqDist Z i j) (projection Z D i j) (sqDist D i j) 0 := by
  have hx : 0 < sqDist Z i j := by linarith
  refine ⟨hx,?_⟩
  have hd : 0 ≤ sqDist D i j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have u : 0 ≤ g (sqDist Z i j) := by
    unfold g
    field_simp
    linarith [pow_le_pow_left₀ (by norm_num) lo 3]
  have l : -(1/2) / sqDist Z i j ≤ 42/(sqDist Z i j)^8-24/(sqDist Z i j)^5 := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) lo 4)
      (pow_nonneg hx.le 3),pow_nonneg hx.le 3]
  have m := (div_le_iff₀ hx).mpr (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_cs Z D i j |>.trans_eq (mul_comm _ _))
  simp only [hess,q,mul_zero,zero_mul,show (0:ℝ)^2 = 0 by norm_num,add_zero]
  rw [div_eq_mul_inv] at m
  rw [div_eq_mul_inv (-(1/2):ℝ)] at l
  linarith only [m,hd,mul_le_mul_of_nonneg_right l (sq_nonneg (2*projection Z D i j)),
    mul_le_mul_of_nonneg_right u hd]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_spread (D : Points 2 5) (hs : rigidSlice reference D) :
    (∑ e ∈ unorderedPairs 5, sqDist D e.1 e.2) = 5*frobSq D := by
  have x := hs.1 0
  have y := hs.1 1
  norm_num [pairs5,sqDist,frobSq,Fin.sum_univ_succ] at x y ⊢
  linarith only [congrArg (fun a : ℝ => a^2) x,congrArg (fun a : ℝ => a^2) y]

def tube (X : Config 2 5) : Prop :=
  let s := Set.Icc (96/100:ℝ) (1024/1000);
  266/100 ≤ sqDist X 0 1 ∧ 266/100 ≤ sqDist X 0 3 ∧ 266/100 ≤ sqDist X 1 2 ∧
  sqDist X 0 4 ∈ s ∧ sqDist X 1 4 ∈ s ∧ sqDist X 0 2 ∈ s ∧ sqDist X 1 3 ∈ s ∧
  sqDist X 2 3 ∈ s ∧ sqDist X 2 4 ∈ s ∧ sqDist X 3 4 ∈ s

set_option maxHeartbeats 3000000 in
theorem wide_hessian (Z D : Points 2 5) (near : frobSq (Z-reference) ≤ (85/1000)^2)
    (bounds : tube Z) (hs : rigidSlice reference D) :
    CollisionFree Z ∧
    HasDerivAt (fun t => ljEnergy 2 5 (segment Z D t)) (sumAlong slope Z D 0) 0 ∧
    HasDerivAt (sumAlong slope Z D) (sumAlong hess Z D 0) 0 ∧
    1/10*frobSq D ≤ sumAlong hess Z D 0 := by
  obtain ⟨r01,r03,r12,r04,r14,r02,r13,r23,r24,r34⟩ := bounds
  have b01 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_longEdgeH D 0 1 r01
  have b03 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_longEdgeH D 0 3 r03
  have b12 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_longEdgeH D 1 2 r12
  have b02 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_shortEdge near D 0 2 (by decide) r02
  have b04 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_shortEdge near D 0 4 (by decide) r04
  have b13 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_shortEdge near D 1 3 (by decide) r13
  have b14 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_shortEdge near D 1 4 (by decide) r14
  have b23 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_shortEdge near D 2 3 (by decide) r23
  have b24 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_shortEdge near D 2 4 (by decide) r24
  have b34 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_shortEdge near D 3 4 (by decide) r34
  have hf : CollisionFree Z := by
    have pos (i j : Fin 5) (lt : i < j) : 0 < sqDist Z i j := by
      fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at lt <;>
        first | exact b01.1 | exact b02.1 | exact b03.1 | exact b04.1 | exact b12.1 |
          exact b13.1 | exact b14.1 | exact b23.1 | exact b24.1 | exact b34.1
    intro i j ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact pos i j lt
    · rw [Five.sym Z j i]; exact pos j i lt
  have e (p : Fin 5 × Fin 5) (hp : p ∈ unorderedPairs 5) :=
    derivatives (show 0 < q (sqDist Z p.1 p.2) (projection Z D p.1 p.2) (sqDist D p.1 p.2) 0 by
      simpa [q] using hf _ _ (Finset.mem_filter.mp hp).2.ne)
  refine ⟨hf,?_,?_,?_⟩
  · simp only [ljEnergy,_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_path Z D,sumAlong]
    exact HasDerivAt.fun_sum (u:=unorderedPairs 5) (fun p hp => (e p hp).1)
  · exact HasDerivAt.fun_sum (u:=unorderedPairs 5) (fun p hp => (e p hp).2)
  · have m := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Hessian_spread D hs
    have s := stiffness D hs
    norm_num [pairs5,sumAlong] at m ⊢
    dsimp only at s
    linarith only [m,s,b01.2,b02.2,b03.2,b04.2,b12.2,b13.2,b14.2,b23.2,b24.2,b34.2]

end
end MorseAnd2DLJ.Five
