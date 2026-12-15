import Stage7CClosure.InteriorInterval
import Stage7CClosure.InteriorOrigin
import Stage7CClosure.InteriorBatches

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6

def LeafBound (z : S6Box) : Prop :=
  ∀ t u : ℝ, (z.ta : ℝ) < t → t ≤ z.tb → (z.uc : ℝ) < u → u ≤ z.ud →
    u * complexResidual certificate spec.alpha profile t u ≤ s6Eval z.poly t u + (z.rem : ℝ)

namespace Dyad
set_option exponentiation.threshold 1024

theorem radial_eq (v : ℕ) : (radius v : ℝ) = val (radial v) := by
  norm_num [radius, radial, val, D]
  ring

theorem pos_eq (v : ℕ) : pos v = val (radial v) := by
  rw [← radial_eq]
  simp [pos,radius]

theorem local_sound {l r lo word : ℕ} {z : Cell} (hh : localCheck l r lo z word = true)
    (ha : 0 < (scale l : ℝ)) :
    LeafBound (box (scale l) (scale r) lo z) := by
  rw [localCheck, Bool.and_eq_true] at hh
  intro t u ht ht' hu hu'
  change (scale l : ℝ) < t at ht
  change t ≤ (scale r : ℝ) at ht'
  change (radius lo : ℝ) < u at hu
  change u ≤ (radius z.hi : ℝ) at hu'
  rw [scale_val] at ht ht' ha
  rw [radial_eq] at hu hu'
  have hp := price_sound hh.1 (u := u) (by rw [pos_eq]; exact hu) (by rw [pos_eq]; exact hu')
  have hp' : val (limb word 120 0 * 2^232) ≤ profile u := by
    refine le_trans (le_of_eq ?_) hp
    norm_num [val,D]
    ring
  have hcheck := hh.2
  unfold residualCheck at hcheck
  have he : u * complexResidual certificate spec.alpha profile t u ≤
      -val ((z.negTop - z.err)*2^252) := by
    split at hcheck
    · exact origin_sound hcheck (ha.trans ht) ht' ((nn _).trans_lt hu) hu' hp'
    · rename_i h
      have hc : 0 < val (radial lo) := by
        have := Nat.pos_of_ne_zero h
        unfold radial val
        have := dpos
        positivity
      exact inside_sound hcheck ha ht ht' hc hu hu' hp'
  refine he.trans ?_
  have hn : (z.negTop : ℝ) ≤ ((z.negTop - z.err : ℕ) : ℝ) + z.err := by
    exact_mod_cast (show z.negTop ≤ z.negTop - z.err + z.err by omega)
  norm_num [box, s6Eval, s6TermEval, val, D]
  linarith only [hn]

theorem pieces_sound {l r lo : ℕ} {z : Cell} {ps : List (ℕ × ℕ)}
    (hh : piecesOK l r lo z ps = true) (ha : 0 < (scale l : ℝ)) :
    LeafBound (box (scale l) (scale r) lo z) := by
  induction ps generalizing lo with
  | nil =>
    rw [piecesOK,beq_iff_eq] at hh
    intro t u _ _ hu hu'
    change (radius lo : ℝ) < u at hu
    rw [hh] at hu
    exact False.elim (hu.not_ge hu')
  | cons p ps ih =>
    obtain ⟨hi,w⟩ := p
    rw [piecesOK,Bool.and_eq_true] at hh
    intro t u ht ht' hu hu'
    rcases le_or_gt u (radius hi : ℝ) with h | h
    · exact local_sound hh.1 ha t u ht ht' hu h
    · exact ih hh.2 t u ht ht' h hu'

theorem leaf_sound {l r lo word : ℕ} {z : Cell} (hh : leafCheck l r lo z word = true)
    (ha : 0 < (scale l : ℝ)) :
    LeafBound (box (scale l) (scale r) lo z) := by
  unfold leafCheck at hh
  split at hh
  · exact local_sound hh ha
  · exact pieces_sound hh ha

/-- Each 144-bit word accompanies one original cell. A zero word leaves
the exact enclosure of that cell to a subsequent proof. -/
def select (done : Bool) (l r lo code : ℕ) : List Cell → List S6Box
  | [] => []
  | c :: cs =>
    let rest := select done l r c.hi (code >>> 144) cs
    if (limb code 144 0 != 0) = done then box (scale l) (scale r) lo c :: rest else rest

def selected (done : Bool) (w : Strip × ℕ) :=
  select done w.1.left w.1.right 0 w.2 w.1.cells

theorem partition {l r lo code : ℕ} {cs : List Cell} {z : S6Box} :
    z ∈ boxes (scale l) (scale r) lo cs ↔
      z ∈ select true l r lo code cs ∨ z ∈ select false l r lo code cs := by
  induction cs generalizing lo code with
  | nil => simp [boxes,select]
  | cons c cs ih =>
    rw [boxes, List.mem_cons, ih (code := code >>> 144)]
    simp only [select]
    cases (limb code 144 0 != 0) <;> simp <;> tauto

theorem selection_sound {l r lo code : ℕ} {cs : List Cell}
    (hc : checkCells l r lo code cs = true) (ha : 0 < (scale l : ℝ)) :
    ∀ z ∈ select true l r lo code cs, LeafBound z := by
  induction cs generalizing lo code with
  | nil => simp [select]
  | cons c cs ih =>
    simp only [checkCells, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    intro z hz
    rw [select] at hz
    split at hz
    · rename_i h
      rw [bne_iff_ne] at h
      rcases List.mem_cons.mp hz with rfl | hm
      · exact leaf_sound (hc.1.resolve_left h) ha
      · exact ih hc.2 z hm
    · exact ih hc.2 z hz

theorem row_band {w : Strip × ℕ} (hw : w ∈ checkedRows) : band w.1 ∈ spec.bands := by
  change band w.1 ∈ strips.map band
  rw [← same_rows]
  exact List.mem_map.mpr ⟨w.1,List.mem_map.mpr ⟨w,hw,rfl⟩,rfl⟩

theorem row_partition (w : Strip × ℕ) (z : S6Box) :
    z ∈ (band w.1).boxes ↔ z ∈ selected true w ∨ z ∈ selected false w :=
  partition

end Dyad

open Dyad

theorem certified_interior : ∀ w ∈ checkedRows, ∀ z ∈ selected true w, LeafBound z := by
  intro w hw z hz
  have h := (corners (row_band hw) ((row_partition w z).mpr (.inl hz))).1
  have hp := List.all_eq_true.mp (compactInteriorOK_bands compact_ok) _ (row_band hw)
  rw [(bandCheck_boxes hp _ ((row_partition w z).mpr (.inl hz))).2.1] at h
  exact selection_sound (List.all_eq_true.mp checked w hw) h z hz

def RemainingInterior : Prop := ∀ w ∈ checkedRows, ∀ z ∈ selected false w, LeafBound z

theorem interior_of_remaining (h : RemainingInterior) : S7CompactInteriorOK certificate spec profile := by
  refine ⟨compact_ok, ?_⟩
  intro b hb z hz
  change b ∈ strips.map band at hb
  rw [← same_rows, List.map_map] at hb
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
  exact ((row_partition w z).mp hz).elim (certified_interior w hw z) (h w hw z)

end Stage7C
