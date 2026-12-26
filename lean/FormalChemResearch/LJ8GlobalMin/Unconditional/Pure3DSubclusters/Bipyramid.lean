module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.LowerBound

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

/-- The polar axis is the third coordinate. The last three points are the equator. -/
def bipyramid (b c : ℝ) : Config 5 :=
  let s := Real.sqrt (b/3)
  let t := Real.sqrt b
  let u := Real.sqrt (axis b c)
  ![![0,0,u/2], ![0,0,-u/2], ![s,0,0], ![-s/2,t/2,0], ![-s/2,-t/2,0]]

structure Shape (X : Config 5) (b c : ℝ) : Prop where
  polar : q X tip = axis b c
  other : ∀ p ∈ rest, q X p = target b c p

set_option maxHeartbeats 1000000 in
theorem bipyramid_shape {b c : ℝ} (h : Box b c) : Shape (bipyramid b c) b c := by
  have hs := Real.sq_sqrt (show 0 ≤ b/3 by linarith [h.bmin])
  have ht := Real.sq_sqrt (show 0 ≤ b by linarith [h.bmin])
  have hu := Real.sq_sqrt (show 0 ≤ axis b c by linarith [(box_axis h).1])
  constructor
  · norm_num [q,tip,sqDist,bipyramid,Fin.sum_univ_three]
    linarith
  · intro p hp
    rw [show rest = {(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)} by decide] at hp
    simp only [mem_insert,mem_singleton] at hp
    unfold axis at hu
    norm_num at hs
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [q,sqDist,bipyramid,Fin.sum_univ_three,target,Fin.lt_def,axis] <;>
      linarith

theorem shape_energy {X : Config 5} {b c : ℝ} (h : Shape X b c) :
    ljEnergy X = energy b c := by
  rw [split_energy, h.polar, sum_congr rfl (show ∀ p ∈ rest,
    ljPair (q X p) = ljPair (target b c p) from fun p hp => congrArg ljPair (h.other p hp)),
    rest_sum]
  norm_num [target,Fin.lt_def,energy]
  ring

theorem shape_region {X : Config 5} {b c : ℝ} (hb : Box b c) (h : Shape X b c) :
    Region X := by
  obtain ⟨hl,hu⟩ := box_axis hb
  obtain ⟨_,_,_,_⟩ := hb
  refine ⟨by rw [h.polar]; linarith, by rw [h.polar]; linarith, ?_⟩
  intro p hp
  rw [h.other p hp]
  unfold target
  split <;> constructor <;> linarith

theorem region_free {X : Config 5} (h : Region X) : CollisionFree X := by
  apply (collisionFree_iff_pair_positive X).2
  intro p hp
  change 0 < q X p
  by_cases h' : p = tip
  · rw [h']; linarith [h.lo]
  · linarith [(h.edges p (mem_erase.mpr ⟨h',hp⟩)).1]

theorem lj3d_n5_witness : CollisionFree (bipyramid baseRef sideRef) ∧
    ljEnergy (bipyramid baseRef sideRef) < -9103852/1000000 := by
  have h := bipyramid_shape ref_box
  exact ⟨region_free (shape_region ref_box h), (shape_energy h).trans_lt ref_energy.2⟩

theorem shape_variance {X : Config 5} {b c : ℝ} (h : Shape X b c) (r s : ℝ) :
    variance X r s = 3*(b-r)^2 + 6*(c-s)^2 := by
  unfold variance err
  rw [sum_congr rfl (show ∀ p ∈ rest,
    (q X p - target r s p)^2 = (target b c p - target r s p)^2 from
      fun p hp => by rw [h.other p hp]), rest_sum]
  norm_num [target,Fin.lt_def]
  ring

theorem inside {b c : ℝ} (h : Box b c) (he : energy b c ≤ energy baseRef sideRef) :
    1 < b ∧ b < 1005/1000 ∧ 995/1000 < c ∧ c < 1 := by
  have hs := bipyramid_shape h
  have hv := ref_support (shape_region h hs)
  rw [shape_variance hs, shape_energy hs] at hv
  have hm : 3*(b-baseRef)^2 + 6*(c-sideRef)^2 ≤ 9/10^12 := by linarith
  unfold baseRef sideRef at hm
  obtain ⟨_,_,_,_⟩ := h
  refine ⟨?_,?_,?_,?_⟩ <;> by_contra! hl <;> nlinarith

end
end Pure3DSubclusters
