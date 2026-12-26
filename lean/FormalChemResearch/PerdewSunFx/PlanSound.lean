module

public import FormalChemResearch.PerdewSunFx.ScoreSound

public import FormalChemResearch.PerdewSunFx.PlanCheck

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

theorem certified {b : Cell} {v : Bool} {a p q : ℕ}
    (ha : a ∈ addresses) (hp : candidates[first a]? = some p) (hq : candidates[second a]? = some q)
    (ok : locatedAt b v a = true) : Profile.Certified b.asBox v p q := by
  obtain ⟨c,p',q',hc,_,ep,eq,h⟩ := profile_domains ha
  rw [hp] at ep
  rw [hq] at eq
  cases ep; cases eq
  simp only [locatedAt,hc,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hv,hr⟩,ht⟩,hu⟩,hw⟩ := ok
  have he : b = c := by cases b; cases c; simp_all only
  rw [hv,he]
  exact ⟨List.mem_of_getElem? hp,List.mem_of_getElem? hq,h⟩

theorem paid_profile {b : Cell} {v : Bool} {i w : ℕ} {g : Table}
    (hw : Bounded w) (hg : Below w g) (ok : profilePass b v w i = true) :
    signAt v b.asBox g := by
  unfold profilePass at ok
  split at ok
  · contradiction
  next a ha =>
    split at ok
    next p q hp hq =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨hl,hr,ht,hu,hv⟩,hs⟩ := ok
      exact score_sound hr ht hu hv hw hg (certified (List.mem_of_getElem? ha) hp hq hl) hs
    · contradiction

theorem entry_floor {w k : ℕ} {g : Table} (hg : Below w g) (h : above w k = true) :
    ∀ i ≤ 62, ∀ j ≤ 61, 0 ≤ g i j + (↑(unitScale*k:ℕ):ℤ) := by
  intro i hi j hj
  have hu := Nat.ble_eq.mp (List.all_eq_true.mp h (62*i+j) (List.mem_range.mpr (by omega)))
  have he : -(k:ℤ) ≤ at64 w i j := by unfold at64;omega
  have hf := (mul_le_mul_of_nonneg_left he (Int.natCast_nonneg unitScale)).trans (hg i hi j hj)
  rw [mul_neg] at hf
  rw [Nat.cast_mul]
  omega

theorem paid_coarse {b : Cell} {w k : ℕ} {g : Table}
    (hg : Below w g) (hc : Coarse.valid (b.r,b.t) (b.u,b.v) (unitScale*k) = true)
    (h : above w k = true) : signAt false b.asBox g := by
  have hv := of_decide_eq_true hc
  have chk : entryCheck g (unitScale*k:ℕ) = true := by
    exact List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun j hj =>
      decide_eq_true (entry_floor hg h i (Nat.le_of_lt_succ (List.mem_range.mp hi))
        j (Nat.le_of_lt_succ (List.mem_range.mp hj)))
  apply sign_of_check chk
  · intro r u hi hr hu ht
    rw [Int.cast_natCast]
    exact Coarse.valid_credit hc hi hr hu ht
  · simp only [Cell.asBox,root]
    exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr hv.1) (by positivity),
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hv.2.2.1) (by positivity)⟩

theorem checked_signs {v : Bool} {p : Plan} {c : Cell} {w : ℕ} {g : Table}
    (hw : Bounded w) (hg : Below w g) (h : check v p c w = true) :
    signs v (shape p) c.asBox g := by
  induction p generalizing c w g with
  | tail => exact fun h => (h rfl).elim
  | plain =>
    have he := entry_floor hg (k:=0) h
    simp only [mul_zero,Nat.cast_zero,add_zero] at he
    exact fun _ => sign_of_entries he _ _
  | pay k =>
    simp only [check,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨rfl,hc⟩,he⟩ := h
    exact fun _ => paid_coarse hg hc he
  | curve i => exact fun _ => paid_profile (i:=i) hw hg h
  | branch a l r il ir =>
    simp only [check,Bool.and_eq_true] at h
    rw [shape,signs,← cell_half _ a false h.1.1,← cell_half _ a true h.1.1]
    exact ⟨il (split_bound hw _ _) (split_below hw hg _ _) h.1.2,
      ir (split_bound hw _ _) (split_below hw hg _ _) h.2⟩

end Replay

end FormalChemResearch.PerdewSunFx.D128
