module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace FormalChemResearch.Common

structure QInterval where
  lo : ℚ
  hi : ℚ
  valid : lo ≤ hi
  deriving DecidableEq

namespace QInterval

def mem (x : ℝ) (I : QInterval) : Prop := I.lo ≤ x ∧ x ≤ I.hi

def point (q : ℚ) : QInterval := ⟨q, q, le_rfl⟩

theorem mem_point (q : ℚ) : mem q (point q) := ⟨le_rfl, le_rfl⟩

def width (I : QInterval) := I.hi - I.lo

def midpoint (I : QInterval) := (I.lo + I.hi) / 2

theorem width_nonneg (I : QInterval) : 0 ≤ I.width := sub_nonneg.mpr I.valid

theorem midpoint_bounds (I : QInterval) : I.lo ≤ I.midpoint ∧ I.midpoint ≤ I.hi := by
  unfold midpoint
  constructor <;> linarith [I.valid]

theorem mem_midpoint (I : QInterval) : mem I.midpoint I := by
  unfold mem
  exact_mod_cast I.midpoint_bounds

def down (k : ℕ) (q : ℚ) : ℚ := ⌊q * 2 ^ k⌋ / (2 : ℚ) ^ k

def up (k : ℕ) (q : ℚ) : ℚ := ⌈q * 2 ^ k⌉ / (2 : ℚ) ^ k

theorem down_le (k : ℕ) (q : ℚ) : down k q ≤ q :=
  (div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ k)).mpr (Int.floor_le _)

theorem le_up (k : ℕ) (q : ℚ) : q ≤ up k q :=
  (le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ k)).mpr (Int.le_ceil _)

def outward (I : QInterval) (k : ℕ) : QInterval :=
  ⟨down k I.lo, up k I.hi, (down_le ..).trans (I.valid.trans (le_up ..))⟩

theorem mem_outward {I : QInterval} {x : ℝ} (hx : mem x I) (k : ℕ) :
    mem x (I.outward k) :=
  ⟨(Rat.cast_le.mpr (down_le ..)).trans hx.1, hx.2.trans (Rat.cast_le.mpr (le_up ..))⟩

end QInterval
end FormalChemResearch.Common
