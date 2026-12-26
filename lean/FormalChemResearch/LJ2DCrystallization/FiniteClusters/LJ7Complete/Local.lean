module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Hessian

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Seven
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Local_interpolate (X D : Points 2 7) (t : ℝ) : Points 2 7 := Seven.segment X D t

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Local_inside {X Y : Points 2 7} (hx : frobSq (X-reference) ≤ (1/1000)^2)
    (hy : frobSq (Y-reference) ≤ (1/1000)^2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    frobSq (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Local_interpolate X (Y-X) t-reference) ≤ (1/1000)^2 := by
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

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Local_slide (X D : Points 2 7) (s t : ℝ) :
    sumAlong Slice.slope (Seven.segment X D t) D (s-t) = sumAlong Slice.slope X D s := by
  unfold sumAlong
  apply Finset.sum_congr rfl
  intro p _
  have l : projection (Seven.segment X D t) D p.1 p.2 =
      projection X D p.1 p.2 + t*sqDist D p.1 p.2 := by
    simp only [projection,sqDist,Seven.segment,Fin.sum_univ_two]
    ring
  have q : sqDist (Seven.segment X D t) p.1 p.2 =
      Slice.q (sqDist X p.1 p.2) (projection X D p.1 p.2) (sqDist D p.1 p.2) t := by
    simp only [projection,sqDist,Seven.segment,Fin.sum_univ_two,Slice.q]
    ring
  rw [l,q]
  unfold Slice.slope Slice.q
  congr 2 <;> ring

open scoped Matrix.Norms.Frobenius in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Local_rest (X D : Points 2 7) (hx : frobSq (X-reference) ≤ (1/1000)^2)
    (hd : rigidSlice reference D) (st : Stationary (ljEnergy 2 7) X) :
    sumAlong Slice.slope X D 0 = 0 := by
  have line := ((hasDerivAt_id' (0:ℝ)).smul_const D).const_add X
  have h := st.1.hasFDerivAt
  rw [st.2] at h
  exact (Seven.wide_hessian X D hx hd).2.1.unique
    (h.comp_hasDerivAt_of_eq 0 line (show X = X + (0:ℝ) • D by simp))

theorem lj7_slice_stationary_unique (X Y : Points 2 7)
    (hx : frobSq (X-reference) ≤ (1/1000)^2) (hy : frobSq (Y-reference) ≤ (1/1000)^2)
    (hd : rigidSlice reference (Y-X))
    (sx : Stationary (ljEnergy 2 7) X) (sy : Stationary (ljEnergy 2 7) Y) : X = Y := by
  let D := Y-X
  let v := sumAlong Slice.slope X D
  let w (t : ℝ) := sumAlong Slice.hess (Seven.segment X D t) D 0
  have der (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt v (w t) t := by
    have h := (Seven.wide_hessian _ _ (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Local_inside hx hy ht) hd).2.2.1
    have m := h.comp_of_eq t ((hasDerivAt_id' t).sub_const t) ((sub_self t).symm)
    rw [mul_one] at m
    exact m.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Local_slide X D s t).symm)
  have z : v 0 = 0 := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Local_rest X D hx hd sx
  have o : v 1 = 0 := by
    unfold v
    rw [← _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Local_slide X D 1 1,sub_self,show Seven.segment X D 1 = Y by
      funext i j; change X i j+1*(Y i j-X i j)=Y i j; ring]
    exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Local_rest Y D hy hd sy
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope v w zero_lt_one
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => der t (Set.Ioo_subset_Icc_self ht))
  rw [o,z,sub_self,zero_div] at e
  have b : 1/10*frobSq D ≤ 0 :=
    (Seven.wide_hessian _ _ (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Local_inside hx hy (Set.Ioo_subset_Icc_self ht)) hd).2.2.2.trans_eq e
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
