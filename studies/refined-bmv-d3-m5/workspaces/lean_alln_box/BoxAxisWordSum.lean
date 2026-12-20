import BoxAxisWordCache
import BoxJetInputRows

namespace RefinedBMV.AllNCubic.Interior
open Finset

theorem box_whole_q_assembled (a : BoxQLabel) (cap stride w : ℕ) (v : Array ℤ) (z : ℤ)
    (hc : ∀ i : Fin (cap+1), a.whole cap i.val ((1 <<< w : ℕ):ℤ)=v[i.val]?.getD 0)
    (hz : boxShiftHorner (w*stride) (cap+1) (fun i => v[i]?.getD 0)=z) :
    a.wholeQ cap stride ((1 <<< w:ℕ):ℤ)=z := by
  have he : boxShiftHorner (w*stride) (cap+1) (fun i => v[i]?.getD 0) =
      boxHorner (((1 <<< w:ℕ):ℤ)^stride) (cap+1) (fun i => v[i]?.getD 0) := by
    simp only [boxShiftHorner,boxHorner,Int.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
    congr 1; funext i t; ring
  rw [←hz,he,box_horner_sum]
  apply sum_congr rfl; intro i hi
  rw [hc ⟨i,mem_range.mp hi⟩,pow_mul]

end RefinedBMV.AllNCubic.Interior
