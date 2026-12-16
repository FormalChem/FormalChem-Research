import Stage7CClosure.SignDomain
import Stage7CClosure.SignCertified
import Stage7CClosure.Reduced7C8

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Sign

private def solved := Factored.completed.map Prod.fst ++ Full.completed ++
    General.completed ++ Adaptive.completed ++ completed

/-- Positions of the original strips in the concatenation of the five
independently certified lists. Equality checks both order and coverage. -/
private def positions : List ℕ := [
  6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 49, 50, 16, 17, 18, 19, 20, 21, 22, 23,
  0, 24, 1, 35, 36, 25, 26, 2, 3, 27, 28, 4, 29, 37, 5, 30, 31, 38, 32, 33,
  39, 40, 34, 41, 42, 43, 44, 45, 51, 46, 47, 52, 53, 48, 54, 55, 56, 57, 59,
  60, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70]

private theorem initial_eq : Signed.plans.take 71 = positions.filterMap (fun i => solved[i]?) :=
  by rfl

theorem initial_complete : ∀ p ∈ Signed.plans.take 71, Complete p := by
  intro p hp
  rw [initial_eq] at hp
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hp
  have hs : p ∈ solved := List.mem_of_getElem? hi
  simp only [solved,List.mem_append] at hs
  intro hm z hz
  have hb := plan_band hm
  rcases hs with (((hf | hx) | hg) | ha) | hd
  · exact (factored_interior p hm hf z hz).nonpos hb hz
  · exact (full_interior p hm hx z hz).nonpos hb hz
  · exact (general_interior p hm hg z hz).nonpos hb hz
  · exact (adaptive_interior p hm ha z hz).nonpos hb hz
  · exact all_complete p hd hm z hz

end Sign

theorem compact_prefix : ∀ b ∈ spec.bands.take 71, BandNonpos b :=
  compact_initial Sign.initial_complete

/-- All positive radii, including the small-scale region and the tails.
The right endpoint is precisely the upper endpoint of strip 70. -/
theorem reduced_slice_prefix :
    ∀ t ∈ Set.Ioc (0 : ℝ) (290231/268435456), ∀ u > 0,
      kernelResidual spec.alpha (complexOffDiagKernel certificate) t u ≤
        profile u / u + t ^ 7 * (profile (t * u) / (t * u)) := by
  have h := initial_slice (r := 290231/268435456) (by decide +kernel) compact_prefix
    (by decide +kernel)
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h

end Stage7C

#print axioms Stage7C.compact_prefix
#print axioms Stage7C.reduced_slice_prefix
