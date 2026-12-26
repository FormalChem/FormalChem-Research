module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Hessian
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Region

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness
namespace MorseAnd2DLJ
noncomputable section
open Five
def _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_interpolate (X D : Points 2 5) (t : ℝ) : Points 2 5 := Five.segment X D t

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_inside {X Y : Points 2 5} (hx : frobSq (X-reference) ≤ (85/1000)^2)
    (hy : frobSq (Y-reference) ≤ (85/1000)^2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    frobSq (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_interpolate X (Y-X) t-reference) ≤ (85/1000)^2 := by
  refine le_trans (b := (1-t)*frobSq (X-reference)+t*frobSq (Y-reference)) ?_ ?_
  · simp only [frobSq,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    change (X i j + t*(Y i j-X i j)-reference i j)^2 ≤
      (1-t)*(X i j-reference i j)^2+t*(Y i j-reference i j)^2
    linarith only [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (Y i j-X i j))]
  · linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hy ht.1]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_relax {X : Config 2 5} (rx : region X) : tube X := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := rx
  have sub : Set.Icc (976/1000:ℝ) (1024/1000) ⊆ Set.Icc (96/100) (1024/1000) :=
    Set.Icc_subset_Icc (by norm_num) le_rfl
  exact ⟨by linarith,by linarith,by linarith,sub d,sub e,sub f,sub g,sub h,sub i,sub j⟩

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_spanEdge (X : Points 2 5) (i j : Fin 5) (hne : i ≠ j) :
    sqDist X i j ≤ 2*frobSq X := by
  let r := fun k => ∑ l, X k l ^ 2
  have le : ∑ k ∈ ({i,j} : Finset (Fin 5)), r k ≤ frobSq X :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp [r,hne,Fin.sum_univ_two] at le
  simp only [sqDist,Fin.sum_univ_two]
  linarith only [le,sq_nonneg (X i 0+X j 0),sq_nonneg (X i 1+X j 1)]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_along_tube {X Y : Points 2 5}
    (hx : frobSq (X-reference) ≤ (85/1000)^2) (hy : frobSq (Y-reference) ≤ (85/1000)^2)
    (rx : region X) (ry : region Y) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    tube (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_interpolate X (Y-X) t) := by
  let Z := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_interpolate X (Y-X) t
  have span (i j : Fin 5) (ne : i ≠ j) : sqDist (Y-X) i j ≤ 8*(85/1000:ℝ)^2 := by
    have a := (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_spanEdge _ i j ne).trans (mul_le_mul_of_nonneg_left hx (by norm_num))
    have b := (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_spanEdge _ i j ne).trans (mul_le_mul_of_nonneg_left hy (by norm_num))
    simp only [sqDist,Matrix.sub_apply,Fin.sum_univ_two] at a b ⊢
    linarith only [a,b,sq_nonneg (X i 0+Y i 0-2*reference i 0-X j 0-Y j 0+2*reference j 0),
      sq_nonneg (X i 1+Y i 1-2*reference i 1-X j 1-Y j 1+2*reference j 1)]
  have chord (i j : Fin 5) :
      sqDist Z i j = (1-t)*sqDist X i j+t*sqDist Y i j-t*(1-t)*sqDist (Y-X) i j := by
    simp only [Z,_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_interpolate,Five.segment,sqDist,Matrix.sub_apply,Fin.sum_univ_two]
    ring
  have low (i j : Fin 5) (ne : i ≠ j) {r : ℝ} (a : r ≤ sqDist X i j)
      (b : r ≤ sqDist Y i j) : r-15/1000 ≤ sqDist Z i j := by
    have m : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
    linarith only [chord i j,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left b ht.1,mul_le_mul m (span i j ne)
        (show 0 ≤ sqDist (Y-X) i j from Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)]
  have sm (i j : Fin 5) (ne : i ≠ j)
      (a : sqDist X i j ∈ Set.Icc (976/1000:ℝ) (1024/1000))
      (b : sqDist Y i j ∈ Set.Icc (976/1000:ℝ) (1024/1000)) :
      sqDist Z i j ∈ Set.Icc (96/100:ℝ) (1024/1000) := by
    refine ⟨by linarith only [low i j ne a.1 b.1],?_⟩
    have p : 0 ≤ sqDist (Y-X) i j := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [chord i j,mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left b.2 ht.1,mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) p]
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := rx
  obtain ⟨A,B,C,D,E,F,G,H,I,J⟩ := ry
  exact ⟨by linarith only [low 0 1 (by decide) a A],by linarith only [low 0 3 (by decide) b B],
    by linarith only [low 1 2 (by decide) c C],sm 0 4 (by decide) d D,sm 1 4 (by decide) e E,
    sm 0 2 (by decide) f F,sm 1 3 (by decide) g G,sm 2 3 (by decide) h H,
    sm 2 4 (by decide) i I,sm 3 4 (by decide) j J⟩

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_slide (X D : Points 2 5) (s t : ℝ) :
    sumAlong Slice.slope (Five.segment X D t) D (s-t) = sumAlong Slice.slope X D s := by
  unfold sumAlong
  apply Finset.sum_congr rfl
  intro p _
  have l : projection (Five.segment X D t) D p.1 p.2 =
      projection X D p.1 p.2 + t*sqDist D p.1 p.2 := by
    simp only [projection,sqDist,Five.segment,Fin.sum_univ_two]
    ring
  have q : sqDist (Five.segment X D t) p.1 p.2 =
      Slice.q (sqDist X p.1 p.2) (projection X D p.1 p.2) (sqDist D p.1 p.2) t := by
    simp only [projection,sqDist,Five.segment,Fin.sum_univ_two,Slice.q]
    ring
  rw [l,q]
  unfold Slice.slope Slice.q
  congr 2 <;> ring

open scoped Matrix.Norms.Frobenius in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_rest (X D : Points 2 5) (hx : frobSq (X-reference) ≤ (85/1000)^2)
    (reg : tube X) (hd : rigidSlice reference D) (st : Stationary (ljEnergy 2 5) X) :
    sumAlong Slice.slope X D 0 = 0 := by
  have line := ((hasDerivAt_id' (0:ℝ)).smul_const D).const_add X
  have h := st.1.hasFDerivAt
  rw [st.2] at h
  exact (Five.wide_hessian X D hx reg hd).2.1.unique
    (h.comp_hasDerivAt_of_eq 0 line (show X = X + (0:ℝ) • D by simp))

theorem lj5_slice_stationary_unique (X Y : Points 2 5)
    (hx : frobSq (X-reference) ≤ (85/1000)^2) (hy : frobSq (Y-reference) ≤ (85/1000)^2)
    (rx : region X) (ry : region Y) (hd : rigidSlice reference (Y-X))
    (sx : Stationary (ljEnergy 2 5) X) (sy : Stationary (ljEnergy 2 5) Y) : X = Y := by
  let D := Y-X
  have tub := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_along_tube hx hy rx ry
  let v := sumAlong Slice.slope X D
  let w (t : ℝ) := sumAlong Slice.hess (Five.segment X D t) D 0
  have der (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt v (w t) t := by
    have h := (Five.wide_hessian _ _ (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_inside hx hy ht) (tub _ ht) hd).2.2.1
    have m := h.comp_of_eq t ((hasDerivAt_id' t).sub_const t) ((sub_self t).symm)
    rw [mul_one] at m
    exact m.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_slide X D s t).symm)
  have z : v 0 = 0 := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_rest X D hx (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_relax rx) hd sx
  have o : v 1 = 0 := by
    unfold v
    rw [← _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_slide X D 1 1,sub_self,show Five.segment X D 1 = Y by
      funext i j; change X i j+1*(Y i j-X i j)=Y i j; ring]
    exact _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_rest Y D hy (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_relax ry) hd sy
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope v w zero_lt_one
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => der t (Set.Ioo_subset_Icc_self ht))
  rw [o,z,sub_self,zero_div] at e
  have b : 1/10*frobSq D ≤ 0 :=
    (Five.wide_hessian _ _ (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Local_inside hx hy (Set.Ioo_subset_Icc_self ht)) (tub _ (Set.Ioo_subset_Icc_self ht)) hd).2.2.2.trans_eq e
  apply Matrix.ext
  intro i j
  have l : (D i j)^2 ≤ frobSq D := by
    refine (Finset.single_le_sum (f := fun k => (D i k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun k => ∑ l, (D k l)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  change (Y i j-X i j)^2 ≤ frobSq D at l
  nlinarith

end
end MorseAnd2DLJ
