module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ2DSeparationAndWitness

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel
namespace MorseAnd2DLJ.Frame
noncomputable section

def spread (x y z w : ℝ) := (x-y)^2 + (z-w)^2 + (x+y-z-w)^2/2

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Frame_estimate (a b c u v t : ℝ)
    (ha : 26/10 ≤ a) (ha' : a ≤ 3) (hb : 95/100 ≤ b) (hb' : b ≤ 2)
    (hc : -1/2 ≤ c) (hc' : c ≤ 1/2) (ht : 0 ≤ t)
    (eq : (a*b-c^2)*t = b*u^2+a*v^2-2*c*u*v) : t ≤ 2*(u^2+v^2) := by
  have det : 2 ≤ a*b-c^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hc')]
  have cross : -2*c*u*v ≤ u^2+v^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (u+v)),
      mul_nonneg (sub_nonneg.mpr hc') (sq_nonneg (u-v)),sq_nonneg u,sq_nonneg v]
  linarith only [mul_le_mul_of_nonneg_right det ht, eq, cross,
    mul_le_mul_of_nonneg_right hb' (sq_nonneg u), mul_le_mul_of_nonneg_right ha' (sq_nonneg v),
    sq_nonneg u]

set_option maxHeartbeats 3000000 in
theorem defect (X : Config 2 4) (a b x y z w : ℝ)
    (A : a = sqDist X 0 1) (B : b = sqDist X 2 3)
    (H : x = sqDist X 0 2) (I : y = sqDist X 0 3)
    (J : z = sqDist X 1 2) (K : w = sqDist X 1 3)
    (ha : a ∈ Set.Icc (26/10:ℝ) 3) (hb : b ∈ Set.Icc (95/100:ℝ) (1062/1000))
    (hx : x ∈ Set.Icc (95/100:ℝ) (1062/1000)) (hy : y ∈ Set.Icc (95/100:ℝ) (1062/1000))
    (hz : z ∈ Set.Icc (95/100:ℝ) (1062/1000)) (hw : w ∈ Set.Icc (95/100:ℝ) (1062/1000)) :
    0 ≤ x+y+z+w-a-b ∧ x+y+z+w-a-b ≤ 2*spread x y z w := by
  let c := (y+z-x-w)/2
  let u := (x+y-z-w)/2
  let v := (y+w-x-z)/2
  let t := x+y+z+w-a-b
  have ht : 0 ≤ t := by
    simp only [t,A,B,H,I,J,K,sqDist,Fin.sum_univ_two]
    linarith only [sq_nonneg (X 0 0 + X 1 0 - X 2 0 - X 3 0),
      sq_nonneg (X 0 1 + X 1 1 - X 2 1 - X 3 1)]
  have eq : (a*b-c^2)*t = b*u^2+a*v^2-2*c*u*v := by
    simp only [c,u,v,t,A,B,H,I,J,K,sqDist,Fin.sum_univ_two]
    ring
  have hc : -1/2 ≤ c ∧ c ≤ 1/2 := by
    unfold c
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,hw.1,hw.2]
  refine ⟨ht, (_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Frame_estimate a b c u v t ha.1 ha.2 hb.1 (by linarith [hb.2]) hc.1 hc.2 ht eq).trans ?_⟩
  unfold u v spread
  linarith only [sq_nonneg (x-y-z+w),sq_nonneg (x+y-z-w),sq_nonneg (x-y),sq_nonneg (z-w)]
end
end MorseAnd2DLJ.Frame
