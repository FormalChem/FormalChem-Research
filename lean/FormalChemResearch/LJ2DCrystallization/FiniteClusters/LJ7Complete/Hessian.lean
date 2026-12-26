module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Alignment
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Stiffness

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

open Slice Curvature
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_subval (Z : Points 2 7) (i : Fin 7) (j : Fin 2) :
    (Z-reference) i j = Z i j - hexagon i j := rfl

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edgeBound (D : Points 2 7) (i j : Fin 7) (hij : i ≠ j) :
    sqDist D i j ≤ 2 * frobSq D := by
  let r := fun k => ∑ l, D k l ^ 2
  have le : ∑ k ∈ ({i,j} : Finset (Fin 7)), r k ≤ frobSq D :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp [r,hij,Fin.sum_univ_two] at le
  simp only [sqDist,Fin.sum_univ_two]
  linarith only [le,sq_nonneg (D i 0+D j 0),sq_nonneg (D i 1+D j 1)]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_cs (Y D : Config 2 7) (i j : Fin 7) :
    (projection Y D i j)^2 ≤ sqDist Y i j * sqDist D i j := by
  simp only [sqDist,projection,Fin.sum_univ_two]
  linarith only [sq_nonneg ((Y i 0-Y j 0)*(D i 1-D j 1)-(Y i 1-Y j 1)*(D i 0-D j 0))]

def segment (Y D : Config 2 7) (t : ℝ) : Config 2 7 := fun i j => Y i j + t*D i j

def sumAlong (f : ℝ → ℝ → ℝ → ℝ → ℝ) (Y D : Config 2 7) (t : ℝ) :=
  ∑ e ∈ unorderedPairs 7, f (sqDist Y e.1 e.2) (projection Y D e.1 e.2) (sqDist D e.1 e.2) t

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_path (Y D : Config 2 7) (i j : Fin 7) (t : ℝ) :
    sqDist (segment Y D t) i j = q (sqDist Y i j) (projection Y D i j) (sqDist D i j) t := by
  simp only [sqDist,projection,segment,q,Fin.sum_univ_two]
  ring

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_shortEdge {Z : Points 2 7} (near : frobSq (Z-reference) ≤ (1/1000)^2)
    (D : Points 2 7) (i j : Fin 7) (ne : i ≠ j)
    (b : sqDist Z i j ∈ Set.Icc (98/100:ℝ) (101/100)) :
    0 < sqDist Z i j ∧ 44*(projection hexagon D i j)^2-2*sqDist D i j ≤
      hess (sqDist Z i j) (projection Z D i j) (sqDist D i j) 0 := by
  have lo := b.1
  have hi := b.2
  have hx : 0 < sqDist Z i j := by linarith
  refine ⟨hx,?_⟩
  have h : 13 ≤ 42/(sqDist Z i j)^8-24/(sqDist Z i j)^5 := by
    field_simp
    linarith [pow_le_pow_left₀ hx.le hi 8,pow_le_pow_left₀ hx.le hi 3]
  have u : -8/10 ≤ g (sqDist Z i j) := by
    unfold g
    field_simp
    linarith [pow_le_pow_left₀ (by norm_num) lo 7,pow_le_pow_left₀ (by norm_num) lo 3]
  have hd : 0 ≤ sqDist D i j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have m : (projection Z D i j-projection hexagon D i j)^2 ≤ 2*(1/1000)^2*sqDist D i j := by
    rw [show projection Z D i j-projection hexagon D i j =
      projection (Z-reference) D i j by simp only [projection,_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_subval]; ring]
    exact (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_cs _ _ _ _).trans (mul_le_mul_of_nonneg_right (by
      linarith [_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edgeBound (Z-reference) i j ne]) hd)
  simp only [hess,q,mul_zero,zero_mul,show (0:ℝ)^2 = 0 by norm_num,add_zero]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (2*projection Z D i j)),
    mul_le_mul_of_nonneg_right u hd,m,hd,sq_nonneg (13*projection Z D i j-11*projection hexagon D i j),
    sq_nonneg (projection hexagon D i j),sq_nonneg (projection Z D i j)]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_longEdgeH {Z : Points 2 7}
    (D : Points 2 7) (i j : Fin 7) (lo : 266/100 ≤ sqDist Z i j) :
    0 < sqDist Z i j ∧ -2*sqDist D i j ≤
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
  have m := (div_le_iff₀ hx).mpr (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_cs Z D i j |>.trans_eq (mul_comm _ _))
  simp only [hess,q,mul_zero,zero_mul,show (0:ℝ)^2 = 0 by norm_num,add_zero]
  rw [div_eq_mul_inv] at m
  rw [div_eq_mul_inv (-(1/2):ℝ)] at l
  linarith only [m,hd,mul_le_mul_of_nonneg_right l (sq_nonneg (2*projection Z D i j)),
    mul_le_mul_of_nonneg_right u hd]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_spread (D : Points 2 7) (hs : rigidSlice reference D) :
    (∑ e ∈ unorderedPairs 7, sqDist D e.1 e.2) = 7*frobSq D := by
  have x := hs.1 0
  have y := hs.1 1
  norm_num [pairs7,sqDist,frobSq,Fin.sum_univ_succ] at x y ⊢
  linarith only [congrArg (fun a : ℝ => a^2) x,congrArg (fun a : ℝ => a^2) y]


theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control (Z : Points 2 7) (near : frobSq (Z-reference) ≤ (1/1000)^2)
    (i j : Fin 7) (ne : i ≠ j) :
    (1-1/250)*sqDist hexagon i j - 1/1000 ≤ sqDist Z i j ∧
    sqDist Z i j ≤ (1+1/250)*sqDist hexagon i j + 1/1000 := by
  have m := (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edgeBound _ i j ne).trans (mul_le_mul_of_nonneg_left near (by norm_num))
  simp only [sqDist,_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_subval,Fin.sum_univ_two] at m ⊢
  constructor
  · linarith only [m,sq_nonneg (250*(Z i 0-Z j 0)-249*(hexagon i 0-hexagon j 0)),
      sq_nonneg (250*(Z i 1-Z j 1)-249*(hexagon i 1-hexagon j 1))]
  · linarith only [m,sq_nonneg (250*(Z i 0-Z j 0)-251*(hexagon i 0-hexagon j 0)),
      sq_nonneg (250*(Z i 1-Z j 1)-251*(hexagon i 1-hexagon j 1))]

theorem wide_hessian (Z D : Points 2 7) (near : frobSq (Z-reference) ≤ (1/1000)^2)
    (hs : rigidSlice reference D) :
    CollisionFree Z ∧
    HasDerivAt (fun t => ljEnergy 2 7 (segment Z D t)) (sumAlong slope Z D 0) 0 ∧
    HasDerivAt (sumAlong slope Z D) (sumAlong hess Z D 0) 0 ∧
    1/10*frobSq D ≤ sumAlong hess Z D 0 := by
  obtain ⟨d01,d02,d03,d04,d05,d06,d12,d13,d14,d15,d16,d23,d24,d25,d26,d34,d35,d36,d45,d46,d56⟩ := distances
  have hp := radius_spec.1
  have e01 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 0 1 (by decide)
  rw [d01] at e01
  have b01 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_shortEdge near D 0 1 (by decide) ⟨by linarith only [e01.1,hp.1],by linarith only [e01.2,hp.2]⟩
  have e02 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 0 2 (by decide)
  rw [d02] at e02
  have b02 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_shortEdge near D 0 2 (by decide) ⟨by linarith only [e02.1,hp.1],by linarith only [e02.2,hp.2]⟩
  have e03 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 0 3 (by decide)
  rw [d03] at e03
  have b03 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_longEdgeH (Z:=Z) D 0 3 (by linarith only [e03.1,hp.1])
  have e04 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 0 4 (by decide)
  rw [d04] at e04
  have b04 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_longEdgeH (Z:=Z) D 0 4 (by linarith only [e04.1,hp.1])
  have e05 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 0 5 (by decide)
  rw [d05] at e05
  have b05 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_longEdgeH (Z:=Z) D 0 5 (by linarith only [e05.1,hp.1])
  have e06 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 0 6 (by decide)
  rw [d06] at e06
  have b06 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_shortEdge near D 0 6 (by decide) ⟨by linarith only [e06.1,hp.1],by linarith only [e06.2,hp.2]⟩
  have e12 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 1 2 (by decide)
  rw [d12] at e12
  have b12 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_longEdgeH (Z:=Z) D 1 2 (by linarith only [e12.1,hp.1])
  have e13 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 1 3 (by decide)
  rw [d13] at e13
  have b13 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_shortEdge near D 1 3 (by decide) ⟨by linarith only [e13.1,hp.1],by linarith only [e13.2,hp.2]⟩
  have e14 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 1 4 (by decide)
  rw [d14] at e14
  have b14 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_longEdgeH (Z:=Z) D 1 4 (by linarith only [e14.1,hp.1])
  have e15 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 1 5 (by decide)
  rw [d15] at e15
  have b15 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_longEdgeH (Z:=Z) D 1 5 (by linarith only [e15.1,hp.1])
  have e16 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 1 6 (by decide)
  rw [d16] at e16
  have b16 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_shortEdge near D 1 6 (by decide) ⟨by linarith only [e16.1,hp.1],by linarith only [e16.2,hp.2]⟩
  have e23 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 2 3 (by decide)
  rw [d23] at e23
  have b23 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_longEdgeH (Z:=Z) D 2 3 (by linarith only [e23.1,hp.1])
  have e24 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 2 4 (by decide)
  rw [d24] at e24
  have b24 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_shortEdge near D 2 4 (by decide) ⟨by linarith only [e24.1,hp.1],by linarith only [e24.2,hp.2]⟩
  have e25 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 2 5 (by decide)
  rw [d25] at e25
  have b25 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_longEdgeH (Z:=Z) D 2 5 (by linarith only [e25.1,hp.1])
  have e26 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 2 6 (by decide)
  rw [d26] at e26
  have b26 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_shortEdge near D 2 6 (by decide) ⟨by linarith only [e26.1,hp.1],by linarith only [e26.2,hp.2]⟩
  have e34 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 3 4 (by decide)
  rw [d34] at e34
  have b34 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_longEdgeH (Z:=Z) D 3 4 (by linarith only [e34.1,hp.1])
  have e35 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 3 5 (by decide)
  rw [d35] at e35
  have b35 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_shortEdge near D 3 5 (by decide) ⟨by linarith only [e35.1,hp.1],by linarith only [e35.2,hp.2]⟩
  have e36 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 3 6 (by decide)
  rw [d36] at e36
  have b36 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_shortEdge near D 3 6 (by decide) ⟨by linarith only [e36.1,hp.1],by linarith only [e36.2,hp.2]⟩
  have e45 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 4 5 (by decide)
  rw [d45] at e45
  have b45 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_shortEdge near D 4 5 (by decide) ⟨by linarith only [e45.1,hp.1],by linarith only [e45.2,hp.2]⟩
  have e46 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 4 6 (by decide)
  rw [d46] at e46
  have b46 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_shortEdge near D 4 6 (by decide) ⟨by linarith only [e46.1,hp.1],by linarith only [e46.2,hp.2]⟩
  have e56 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_edge_control Z near 5 6 (by decide)
  rw [d56] at e56
  have b56 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_shortEdge near D 5 6 (by decide) ⟨by linarith only [e56.1,hp.1],by linarith only [e56.2,hp.2]⟩
  have hf : CollisionFree Z := by
    have pos (i j : Fin 7) (lt : i < j) : 0 < sqDist Z i j := by
      fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at lt <;>
        first | exact b01.1 | exact b02.1 | exact b03.1 | exact b04.1 | exact b05.1 | exact b06.1 | exact b12.1 | exact b13.1 | exact b14.1 | exact b15.1 | exact b16.1 | exact b23.1 | exact b24.1 | exact b25.1 | exact b26.1 | exact b34.1 | exact b35.1 | exact b36.1 | exact b45.1 | exact b46.1 | exact b56.1
    intro i j ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact pos i j lt
    · rw [Seven.sym Z j i]; exact pos j i lt
  have e (p : Fin 7 × Fin 7) (hp : p ∈ unorderedPairs 7) :=
    derivatives (show 0 < q (sqDist Z p.1 p.2) (projection Z D p.1 p.2) (sqDist D p.1 p.2) 0 by
      simpa [q] using hf _ _ (Finset.mem_filter.mp hp).2.ne)
  refine ⟨hf,?_,?_,?_⟩
  · simp only [ljEnergy,_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_path Z D,sumAlong]
    exact HasDerivAt.fun_sum (u:=unorderedPairs 7) (fun p hp => (e p hp).1)
  · exact HasDerivAt.fun_sum (u:=unorderedPairs 7) (fun p hp => (e p hp).2)
  · have m := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Hessian_spread D hs
    have s := stiffness D hs
    norm_num [pairs7,sumAlong] at m ⊢
    have f : 0 ≤ frobSq D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [m,s,f,b01.2,b02.2,b03.2,b04.2,b05.2,b06.2,b12.2,b13.2,b14.2,b15.2,b16.2,b23.2,b24.2,b25.2,b26.2,b34.2,b35.2,b36.2,b45.2,b46.2,b56.2]

end
end MorseAnd2DLJ.Seven
