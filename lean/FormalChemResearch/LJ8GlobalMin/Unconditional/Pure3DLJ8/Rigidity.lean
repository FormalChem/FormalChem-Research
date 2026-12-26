module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Stationary
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Alignment
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Strict
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.TreeReplay

@[expose] public section
set_option warningAsError false

open Matrix LJ8SoundnessKernel LJ8RigidityUniqueness Finset
namespace Pure3DLJ8
noncomputable section
set_option maxHeartbeats 6000000

namespace Rigidity

theorem center_stationary {X : Point} (hs : Stationary X) : Stationary (center X) := by
  intro D
  have e (t : ℝ) : ljEnergy ((show Point from center X) + t • D) = ljEnergy (X+t • D) := by
    simp only [ljEnergy,center_add]
  simp_rw [e]
  exact hs D

theorem center_moment {D : Point} (hd : centered D) (X : Point) (a b : Fin 3) :
    moment D (center X) a b = moment D X a b := by
  simp only [moment,center_eq,mul_sub,sum_sub_distrib,← sum_mul,hd a,hd b,zero_mul,sub_zero]

theorem center_strict {X : Point} (h : Near X) (hs : Stationary X) (Z : Points 8)
    (hr : rigidSlice (center X) (Z-center X)) (hd : frobNorm (Z-center X) ≤ 1/25)
    (hne : Z ≠ center X) : ljEnergy (center X) < ljEnergy Z := by
  let D := Z-center X
  have hm : moment D X 1 2 = 0 ∧ moment D X 2 0 = 0 ∧ moment D X 0 1 = 0 := by
    rw [← center_moment hr.1,← center_moment hr.1,← center_moment hr.1]
    exact ⟨by simpa [cross_apply,Finset.sum_apply,moment,D] using congrFun hr.2 0,
      by simpa [cross_apply,Finset.sum_apply,moment,D] using congrFun hr.2 1,
      by simpa [cross_apply,Finset.sum_apply,moment,D] using congrFun hr.2 2⟩
  have he : ljEnergy Z = ljEnergy (X + (show Point from D)) := by
    have he' : ljEnergy (center X + D) = ljEnergy (X + (show Point from D)) :=
      sum_congr rfl fun _ _ => congrArg ljPair (center_add X D _ _)
    simpa only [D,add_sub_cancel] using he'
  rw [center_energy,he]
  exact strict_growth h hs D hr.1 hm.1 hm.2.1 hm.2.2 hd (sub_ne_zero.mpr hne)

theorem near_mask {X : Point} (hx : Near X) : HasMask (center X) 153240326 := by
  have bits : ∀ i j : Fin 8, i < j →
      ((153240326:ℕ).testBit (edgeIndex i j) = true ↔ 4 ≤ band (i,j)) := by
    decide +kernel
  have lo (k : Fin 6) (h : 4 ≤ k) : 199/100 < (limits k).1 := by
    fin_cases k <;> norm_num [limits] at *
  have hi (k : Fin 6) (h : ¬4 ≤ k) :
      (9013/10000 : ℝ)^2 ≤ (limits k).1 ∧ (limits k).2 ≤ 2200352685077939/1125899906842624 := by
    fin_cases k <;> norm_num [limits] at *
  have f (i j : Fin 8) (hij : i < j) :
      Weak X i j ↔ (153240326:ℕ).testBit (edgeIndex i j) = true := by
    obtain ⟨a,b⟩ := near_bounds hx (i,j) (mem_filter.mpr ⟨mem_univ _,hij⟩)
    rw [bits i j hij]
    by_cases ht : 4 ≤ band (i,j)
    · exact iff_of_true (long_weak ((lo _ ht).trans_le a)) ht
    · exact iff_of_false (LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_le_qlow _
        ((hi _ ht).1.trans a) (b.trans (hi _ ht).2)).not_ge ht
  intro i j ne
  unfold Weak
  rw [center_dist]
  rcases lt_or_gt_of_ne ne with h|h
  · exact f i j h
  · rw [Pure3DSubclusters.sq_symm X i j,show edgeIndex i j = edgeIndex j i
      by simp [edgeIndex,min_comm i.val j.val,max_comm i.val j.val]]
    exact f j i h

end Rigidity

/-- Properties of the centred stationary point, with the v2 labelling. -/
structure Certified (Y : Points 8) : Prop where
  free : CollisionFree Y
  stationary : Stationary Y
  mask : HasMask Y 153240326
  energy : exactEnergyLower ≤ ljEnergy Y ∧ ljEnergy Y ≤ exactEnergyUpper
  centered : LJ8RigidityUniqueness.centered Y
  gram : gramLower V2.lambda (Yᵀ * Y)
  error : referenceError Y V2.ref ≤ V2.errorSq
  strict : ∀ Z : Points 8, rigidSlice Y (Z-Y) → frobNorm (Z-Y) ≤ 1/25 →
    Z ≠ Y → ljEnergy Y < ljEnergy Z

theorem Certified.upper {Y : Points 8} (h : Certified Y) : ljEnergy Y ≤ U8 :=
  h.energy.2.trans energy_width.2.le

theorem lj8_rigidity : ∃ Y : Points 8, Certified Y := by
  obtain ⟨X,hX,h⟩ := Rigidity.exists_fixed
  have hs := Rigidity.stationary_of_fixed hX h
  have hn := hX.wide.near
  refine ⟨Rigidity.center X,?_,Rigidity.center_stationary hs,Rigidity.near_mask hn,?_,
    Rigidity.center_centered X,Rigidity.gram_bound hX,?_,Rigidity.center_strict hn hs⟩
  · intro i j ne
    rw [Rigidity.center_dist]
    exact Rigidity.near_free hn i j ne
  · rw [Rigidity.center_energy]; exact stationary_energy hX hs
  · rw [Rigidity.center_error]; exact Rigidity.ref_bound hX

end
end Pure3DLJ8
