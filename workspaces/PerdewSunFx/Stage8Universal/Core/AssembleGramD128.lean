import Stage8Universal.Core.BoundsD128
import Stage8Universal.Core.GramD128
import Stage8Universal.Core.GramD128_17
import Stage8Universal.Core.GramD128_33
import Stage8Universal.Core.GramD128_49
import Stage8Universal.Core.GramD128_65
import Stage8Universal.Core.GramD128_81
import Stage8Universal.Core.GramD128_97
import Stage8Universal.Core.GramD128_113
import Stage8Universal.Core.GramD128_129
import Stage8Universal.Core.GramD128_145
import Stage8Universal.Core.GramD128_161
import Stage8Universal.Core.GramD128_177
import Stage8Universal.Core.GramD128_193
import Stage8Universal.Core.GramD128_209
import Stage8Universal.Core.GramD128_225
import Stage8Universal.Core.GramD128_241
import Stage8Universal.Core.GramLinesD128

namespace Stage8Universal.Core

theorem column_entry {d width wd n j : Nat} {s v : Int}
    (h : verifyColumn d width wd s v n = true) (hj : j < n) :
    matrixEntry d width wd j s = v / 2^(64*(d+1-j)) % 2^64 - 2^63 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [verifyColumn, Bool.and_eq_true, beq_iff_eq] at h
    by_cases he : j = n
    · subst j; exact h.1
    · exact ih h.2 (by omega)

theorem matrix_entry {d bits width wd k j i : Nat} {ls cols : List Int}
    (h : verifyColumns d bits width wd ls k cols = true) (hi : i < cols.length) (hj : j < d+2) :
    matrixEntry d width wd j (shiftPacked d bits width (k+i) ls (2*d-1)) =
      cols[i] / 2^(64*(d+1-j)) % 2^64 - 2^63 := by
  induction cols generalizing i k with
  | nil => simp at hi
  | cons a cs ih =>
    simp only [verifyColumns, Bool.and_eq_true] at h
    cases i with
    | zero => exact column_entry h.1 hj
    | succ i =>
      rw [List.getElem_cons_succ, show k+i.succ = k+1+i by omega]
      exact ih h.2 (by simp at hi; exact hi)

end Stage8Universal.Core

namespace Stage8Universal.D128
open Core
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def columns := (((((((((((((((columns1 ++ columns17) ++ columns33) ++ columns49) ++ columns65) ++ columns81) ++ columns97) ++ columns113) ++ columns129) ++ columns145) ++ columns161) ++ columns177) ++ columns193) ++ columns209) ++ columns225) ++ columns241)

theorem columns_length : columns.length = 258 := by decide +kernel

theorem gram_verified : verifyColumns 128 576 1024 weightDen
    ((List.range 128).map fun i => gramLine 576 i (packedFactors 576 factors)) 1 columns = true := by
  rw [gramLines_eq]
  have through32 := joinColumns gram_1 gram_17 (by decide +kernel)
  have through48 := joinColumns through32 gram_33 (by decide +kernel)
  have through64 := joinColumns through48 gram_49 (by decide +kernel)
  have through80 := joinColumns through64 gram_65 (by decide +kernel)
  have through96 := joinColumns through80 gram_81 (by decide +kernel)
  have through112 := joinColumns through96 gram_97 (by decide +kernel)
  have through128 := joinColumns through112 gram_113 (by decide +kernel)
  have through144 := joinColumns through128 gram_129 (by decide +kernel)
  have through160 := joinColumns through144 gram_145 (by decide +kernel)
  have through176 := joinColumns through160 gram_161 (by decide +kernel)
  have through192 := joinColumns through176 gram_177 (by decide +kernel)
  have through208 := joinColumns through192 gram_193 (by decide +kernel)
  have through224 := joinColumns through208 gram_209 (by decide +kernel)
  have through240 := joinColumns through224 gram_225 (by decide +kernel)
  exact joinColumns through240 gram_241 (by decide +kernel)

theorem within_le {v : Int} {n j : Nat} (h : within v n = true) (hj : j < n) :
    (decode v j).natAbs ≤ 10 * 2^56 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [within, Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases he : j = n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem column_range : (columns.all fun v => within v 130) = true := by
  simp only [columns, List.all_append,
    within_1, within_17, within_33, within_49,
    within_65, within_81, within_97, within_113,
    within_129, within_145, within_161, within_177,
    within_193, within_209, within_225, within_241]
  rfl

def Ctab (j k : Nat) := decode (columns[k-1]?.getD 0) j

theorem Ctab_bound (j : Nat) (hj : j < 130) (k : Nat) (hk : k < 258) :
    (Ctab j (k+1)).natAbs ≤ 10 * 2^56 := by
  have h : k < columns.length := by rw [columns_length]; exact hk
  rw [Ctab,Nat.add_sub_cancel,List.getElem?_eq_getElem h,Option.getD_some]
  exact within_le (List.all_eq_true.mp column_range _ (List.getElem_mem h)) hj

theorem Ctab_eq (j : Nat) (hj : j < 130) (k : Nat) (hk : k < 258) :
    Ctab j (k+1) = matrixEntry 128 1024 weightDen j (shiftPacked 128 576 1024 (k+1) gramLines 255) := by
  have h : k < columns.length := by rw [columns_length]; exact hk
  have g := gram_verified
  rw [gramLines_eq] at g
  rw [Ctab,Nat.add_sub_cancel,List.getElem?_eq_getElem h,Option.getD_some,
    Nat.add_comm k 1]
  exact (matrix_entry g h hj).symm

end Stage8Universal.D128
