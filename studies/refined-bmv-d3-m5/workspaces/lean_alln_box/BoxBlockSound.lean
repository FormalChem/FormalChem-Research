import BoxLaneBlock
import BoxTileEval
import BoxJetCheck

namespace RefinedBMV.AllNCubic.Interior
open Finset

private def blockList (b h : ℤ) (t : List ℤ) := t.foldr (fun c z => c+h+b*z) 0

private theorem block_list_read (b h : ℤ) (hb : 0<b) (t : List ℤ) (j : ℕ)
    (hj : j<t.length) (hd : ∀ z ∈ t, 0≤z+h ∧ z+h<b) :
    ((blockList b h t / b^j)%b)-h = t[j]?.getD 0 := by
  induction t generalizing j with
  | nil => simp at hj
  | cons u t ih =>
    have hu := hd u (by simp)
    have H : blockList b h (u::t) = u+h+blockList b h t*b := by
      simp [blockList,mul_comm]
    cases j with
    | zero =>
      rw [H,pow_zero,Int.ediv_one,Int.add_mul_emod_self_right,Int.emod_eq_of_lt hu.1 hu.2]
      simp
    | succ j =>
      rw [H,pow_succ',←Int.ediv_ediv_of_nonneg hb.le,Int.add_mul_ediv_right _ _ hb.ne',
        Int.ediv_eq_zero_of_lt hu.1 hu.2,zero_add]
      simpa using ih j (by simpa using hj) (fun z hz => hd z (by simp [hz]))

theorem box_unsigned_read (w : ℕ) (xs : Array ℤ) (j : ℕ) (hj : j<xs.size)
    (bounds : ∀ z ∈ xs.toList, 0≤z+((1 <<< w:ℕ):ℤ)/2 ∧ z+((1 <<< w:ℕ):ℤ)/2 < ((1 <<< w:ℕ):ℤ)) :
    boxBlockDigit w j (boxUnsignedBlock w xs) = xs[j]?.getD 0 := by
  let b : ℤ := (1 <<< w:ℕ)
  have hb : 0 < b := by
    change (0:ℤ)<((1 <<< w:ℕ):ℤ)
    exact_mod_cast (show 0<(1 <<< w:ℕ) by simp [Nat.shiftLeft_eq])
  have h := block_list_read b (b/2) hb xs.toList j (by simpa using hj) bounds
  simpa only [blockList,Array.foldr_toList,Array.getElem?_toList,boxBlockDigit,boxUnsignedBlock,box_shift_as_power,b] using h

theorem box_stage_signed_entry (w slots l stride d j : ℕ) (hj : j≤d) (z : ℤ) (r : BoxIntegerJet)
    (hsize : d<r.coeffs.size)
    (bounds : ∀ v ∈ r.coeffs.toList, 0≤v+((1 <<< w:ℕ):ℤ)/2 ∧ v+((1 <<< w:ℕ):ℤ)/2 < ((1 <<< w:ℕ):ℤ))
    (h : boxStageBlock w slots l stride d z = boxUnsignedBlock w r.coeffs) :
    boxLane w slots (stride*l+j) z = r.atDegree j := by
  change boxLaneBlock w slots (stride*l) (d+1) z = _ at h
  rw [←box_block_digit_eq_lane w slots (stride*l) d j hj,h]
  exact box_unsigned_read w r.coeffs j (hj.trans_lt hsize) bounds

theorem box_stage_prefix_values (w slots l stride d : ℕ) (z : ℤ) :
    boxStagePrefixSum w slots l stride d z = ∑ j ∈ range (d+1), boxLane w slots (stride*l+j) z := by
  have listsum (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,ih,sum_range_succ]
  unfold boxStagePrefixSum
  rw [listsum]
  apply sum_congr rfl; intro j hj
  exact box_block_digit_eq_lane w slots (stride*l) d j (by simpa using hj) z

end RefinedBMV.AllNCubic.Interior
