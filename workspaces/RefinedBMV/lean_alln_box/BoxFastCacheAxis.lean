import BoxFastCacheData
import BoxFastPrefix
import BoxAxisWordSum
import BoxAxisCache

namespace RefinedBMV.AllNCubic.Interior
open Finset

theorem box_fast_axis_checked (a : BoxQLabel) (kb k d : ℕ) (b v m : ℤ)
    (hr : 0≤a.thirds) (hk : k≤kb) (hb : 0<b) (h : boxFastAxisWitness a kb k d b v m) :
    a.jet kb k d b = v ∧ a.mass kb k d = m := by
  constructor
  · exact (box_fast_prefix_eq _ _ hr hb _ _ _ _ _ hk h.1).symm.trans h.2.1
  · have H := box_fast_prefix_mass _ _ hr hb kb k a.degree a.step d hk h.1
    rw [h.2.1] at H
    exact H.symm.trans h.2.2

theorem box_fast_q_join (a : BoxQLabel) (cap d stride w : ℕ) (v m : Array ℤ) (out total : ℤ)
    (hc : ∀ i : Fin (cap+1), a.jet cap i.val d ((1 <<< w:ℕ):ℤ) = v[i.val]?.getD 0 ∧
      a.mass cap i.val d = m[i.val]?.getD 0)
    (hz : boxShiftHorner (w*stride) (cap+1) (fun i => v[i]?.getD 0)=out)
    (hm : (∑ i ∈ range (cap+1), m[i]?.getD 0)=total) :
    a.qJet cap d stride ((1 <<< w:ℕ):ℤ)=out ∧ a.qMass cap d=total := by
  have he : boxShiftHorner (w*stride) (cap+1) (fun i => v[i]?.getD 0) =
      boxHorner (((1 <<< w:ℕ):ℤ)^stride) (cap+1) (fun i => v[i]?.getD 0) := by
    simp only [boxShiftHorner,boxHorner,Int.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
    congr 1; funext i t; ring
  constructor
  · rw [←hz,he,box_horner_sum]
    apply sum_congr rfl; intro i hi
    rw [(hc ⟨i,mem_range.mp hi⟩).1,pow_mul]
  · rw [←hm]; exact sum_congr rfl fun i hi => (hc ⟨i,mem_range.mp hi⟩).2

end RefinedBMV.AllNCubic.Interior
