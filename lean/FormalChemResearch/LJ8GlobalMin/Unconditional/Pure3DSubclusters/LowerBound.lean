module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Support

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

def baseRef : ℝ := 100290916/100000000
def sideRef : ℝ := 99581815/100000000

theorem ref_box : Box baseRef sideRef := by
  constructor <;> norm_num [baseRef,sideRef]

set_option maxHeartbeats 1000000 in
theorem ref_energy :
    -71123847/7812500 + 9/10^12 ≤ energy baseRef sideRef ∧
    energy baseRef sideRef < -9103852/1000000 := by
  norm_num [energy,axis,baseRef,sideRef,ljPair]

set_option maxHeartbeats 1000000 in
theorem ref_support {X : Config 5} (hr : Region X) :
    energy baseRef sideRef + variance X baseRef sideRef - 9*(1/10^12) ≤ ljEnergy X :=
  support hr ref_box (by norm_num [slope,axis,baseRef,sideRef])
    (by norm_num [slope,axis,baseRef,sideRef])

/-- The untruncated three-dimensional five-particle bound in LJ8 normalization. -/
theorem lj3d_n5_energy_lower_bound (X : Config 5) (hx : CollisionFree X) :
    -71123847/7812500 ≤ ljEnergy X := by
  obtain ⟨Y,hy,he,hm,_⟩ := sorted X hx
  rw [← he]
  by_cases h : ljEnergy Y ≤ -9103852/1000000
  · have hr := region_of_low hy hm h
    linarith [ref_energy.1, ref_support hr, (variance_bounds hr ref_box).1]
  · linarith

end
end Pure3DSubclusters
