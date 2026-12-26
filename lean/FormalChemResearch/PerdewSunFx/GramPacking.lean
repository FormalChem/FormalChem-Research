module

public import FormalChemResearch.PerdewSunFx.WindowPacking

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

@[expose] def rawMoment (rs : List Row) (i j : ℕ) : ℤ :=
  (rs.map fun r => (r.weight:ℤ) * shiftedMode r i * shiftedMode r j).sum

theorem raw_bound (rs : List Row) (hs : rs ⊆ factors) (i j : ℕ) :
    |rawMoment rs i j| ≤ rs.length * (2:ℤ)^527 := by
  induction rs with
  | nil => simp [rawMoment]
  | cons r rs ih =>
    have hr := hs List.mem_cons_self
    have hw : |(r.weight:ℤ)| ≤ 2^107 := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (row_bounds hr).1
    have h := mul_le_mul (mul_le_mul hw (mode_bound hr i) (abs_nonneg _) (by positivity))
      (mode_bound hr j) (abs_nonneg _) (by positivity)
    rw [rawMoment,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm ((rs.length:ℤ)*_)]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih (fun _ ht => hs (List.mem_cons_of_mem r ht))))
    rw [abs_mul,abs_mul]
    exact h.trans (by norm_num)

@[expose] def windows (rs : List Row) : List (ℤ × ℤ) :=
  rs.map fun r => (r.weight,stackWindow r 128)

@[expose] def gramWord (xs : List (ℤ × ℤ)) (i : ℕ) : ℤ :=
  (xs.map fun p => p.1 * lane windowBase i p.2 * p.2).sum

theorem gram_encoding (rs : List Row) (hs : rs ⊆ factors) {i : ℕ} (hi : i < 131) :
    gramWord (windows rs) i = encode windowBase 131 (rawMoment rs i) := by
  induction rs with
  | nil => simp [gramWord,windows,encode,rawMoment]
  | cons r rs ih =>
    have hm : rawMoment (r::rs) i = fun j =>
        (r.weight:ℤ)*shiftedMode r i*shiftedMode r j + rawMoment rs i j := by
      funext j
      simp [rawMoment]
    rw [hm,encode_add,encode_scale,← window_encoding,← ih (fun _ h => hs (List.mem_cons_of_mem r h))]
    simp only [windows,List.map_cons,gramWord,List.sum_cons,
      recover_window (hs List.mem_cons_self) hi]

@[expose] def lines128 : List ℤ :=
  (List.range 128).map fun i => gramWord (windows factors) (i+3)

@[expose] def readMoment (lines : List ℤ) (i j : ℕ) : ℤ :=
  lane windowBase (j+3) (lines[i]?.getD 0) * (-1)^(i+j) * momentScale i j

theorem recover_moment {i j : ℕ} (hi : i < 128) (hj : j < 128) :
    readMoment lines128 i j = momentMatrix factors i j := by
  have hl : i < (List.range 128).length := by simpa
  have hb (l : ℕ) (_ : l < 131) : 4 * |rawMoment factors (i+3) l| ≤ windowBase := by
    refine (mul_le_mul_of_nonneg_left (raw_bound factors (by exact List.Subset.refl _) _ _) (by norm_num : (0:ℤ) ≤ 4)).trans ?_
    rw [factor_shape.1,windowBase]
    norm_num
  simp only [readMoment,lines128,List.getElem?_map,List.getElem?_eq_getElem hl,
    List.getElem_range,Option.map_some,Option.getD_some,gram_encoding factors (List.Subset.refl _)
      (show i+3 < 131 by omega),lane_encode (by unfold windowBase; norm_num : 4 ≤ windowBase)
        hb (show j+3 < 131 by omega)]
  suffices ∀ rs : List Row, rawMoment rs (i+3) (j+3) * (-1)^(i+j) * momentScale i j =
      momentMatrix rs i j from this factors
  intro rs
  induction rs with
  | nil => simp [rawMoment,momentMatrix]
  | cons r rs ih =>
    simp only [rawMoment,momentMatrix,List.map_cons,List.sum_cons] at ih ⊢
    rw [add_mul,add_mul,ih,shiftedMode_eq,shiftedMode_eq,pow_add]
    ring

end FormalChemResearch.PerdewSunFx.D128
