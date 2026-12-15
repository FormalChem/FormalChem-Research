import Stage7CClosure.Bounds
import Stage7CClosure.Coordinates
import PerdewSunSchurPSD6.S6ComplexGram

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6

def rateE (i : Fin 8) : ℝ := pN i.val / 2^35
def rateY (i : Fin 14) : ℝ := yN i.val / 2^35

theorem rateE_range (i : Fin 8) : 1 / 25 ≤ rateE i ∧ rateE i ≤ 800 := by
  have hh := each_lt p_bounds i.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have hl : (2 : ℝ)^35 ≤ 25 * pN i.val := by exact_mod_cast hh.1
  have hr : (pN i.val : ℝ) ≤ 800 * 2^35 := by exact_mod_cast hh.2
  unfold rateE
  constructor <;> linarith

theorem rateY_zero : rateY 0 = 1 / 256 := by
  have h : yN 0 = 134217728 := by decide +kernel
  norm_num [rateY, h]

theorem rateY_range (i : Fin 14) (hi : i ≠ 0) : 1 / 32 ≤ rateY i ∧ rateY i ≤ 500 := by
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  have hh := each_lt y_bounds i.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have hl : (2 : ℝ)^35 ≤ 32 * yN (i.val+1) := by exact_mod_cast hh.1
  have hr : (yN (i.val+1) : ℝ) ≤ 500 * 2^35 := by exact_mod_cast hh.2
  simp only [rateY, Fin.val_succ]
  constructor <;> linarith

def decode {ι : Type} (index : ι → ℕ) (b : Block) : CBlock ι where
  mode := .phasor (b.freq / 8)
  rank := b.rows.length
  v0 l := (row b l.val).coord 0
  v l i := (row b l.val).coord (index i + 1)

def eIndex (i : Fin 8 × Fin 7) := 7 * i.1.val + i.2.val

def certificate : ComplexCertSpec where
  nE := 8
  nY := 14
  p := rateE
  y := rateY
  p_pos i := lt_of_lt_of_le (by norm_num) (rateE_range i).1
  y_pos i := by
    by_cases h : i = 0
    · rw [h, rateY_zero]; norm_num
    · exact lt_of_lt_of_le (by norm_num) (rateY_range i h).1
  nBE := blocksE.length
  nBY := blocksY.length
  E i := decode eIndex (block blocksE i.val)
  Y i := decode Fin.val (block blocksY i.val)

theorem contact_cost : c0C certificate = 54899929631835153597077 / 151115727451828646838272 := by
  change decodedMass blocksE + decodedMass blocksY = _
  rw [decodedMass_eq, decodedMass_eq, ← add_div, ← Nat.cast_add, mass_eq]
  norm_num [massN]

theorem y_slow_vanish (b : Fin 7) (l : Fin (certificate.Y b).rank)
    (h : b.val ≠ 0 ∨ l.val ≠ 5) : (certificate.Y b).v l (0 : Fin 14) = 0 := by
  let r := row (block blocksY b.val) l.val
  have hz : r.wt 1 = 0 := by
    have hb : b.val < 7 := b.isLt
    have hl : l.val < (block blocksY b.val).rows.length := l.isLt
    by_cases h0 : b.val = 0
    · rw [h0] at hl
      change l.val < 6 at hl
      unfold r
      rw [h0]
      exact eq_of_beq (each_lt y_slow_first (show l.val < 5 by omega))
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk] at hl
      unfold r
      rw [hk]
      exact eq_of_beq (each_lt (each_lt y_slow_other (show k < 6 by omega)) hl)
  change r.coord 1 = 0
  have he := r.coord_sq 1
  rw [hz, Nat.cast_zero, zero_div] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)

theorem y_last :
    let b : Fin 7 := 0
    let l : Fin (certificate.Y b).rank := ⟨5, by exact Nat.lt_succ_self 5⟩
    (certificate.Y b).v l (0 : Fin 14) = ((-1 / 8 : ℝ) : ℂ) ∧
    (certificate.Y b).v0 l = ((1 / 32768 : ℝ) : ℂ) := by
  let r := row (block blocksY 0) 5
  have hr : r.x 1 = 2^49 ∧ r.x 0 = 2^37 ∧ r.y 1 = 0 ∧ r.y 0 = 0 ∧
      limb r.negRe 1 1 = 1 ∧ limb r.negRe 1 0 = 0 := by
    unfold r; decide +kernel
  change r.coord 1 = _ ∧ r.coord 0 = _
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hr
  constructor <;> apply Complex.ext <;> norm_num [Row.coord, signed, h1,h2,h3,h4,h5,h6]

end Stage7C
