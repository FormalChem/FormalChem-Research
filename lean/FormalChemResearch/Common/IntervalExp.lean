module

public import FormalChemResearch.Common.IntervalArith
public import Mathlib.Data.Rat.BigOperators

@[expose] public section
namespace FormalChemResearch.Common.QInterval

def taylor (q : ℚ) (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range n, q ^ m / m.factorial

def remainder (q : ℚ) (n : ℕ) : ℚ :=
  |q| ^ n * (n.succ / ((n.factorial : ℚ) * n))

def unitExp (q : ℚ) (n : ℕ) : QInterval :=
  let a := taylor q (n+1)
  let b := remainder q (n+1)
  ⟨a - b, a + b, sub_le_self _ (by unfold b remainder; positivity) |>.trans
    (le_add_of_nonneg_right (by unfold b remainder; positivity))⟩

theorem mem_unitExp (q : ℚ) (n : ℕ) (h : |q| ≤ 1) :
    mem (Real.exp q) (unitExp q n) := by
  have hq : |(q : ℝ)| ≤ 1 := by exact_mod_cast h
  have e := abs_le.mp (Real.exp_bound hq (Nat.succ_pos n))
  simp only [mem, unitExp, taylor, remainder]
  push_cast at e ⊢
  have convertBound {a b c : ℝ} (he : -c ≤ a - b ∧ a - b ≤ c) :
      b - c ≤ a ∧ a ≤ b + c := by constructor <;> linarith [he.1, he.2]
  exact convertBound e

def chunks (q : ℚ) : ℕ := ⌈|q|⌉₊ + 1

def expPoint (q : ℚ) (n : ℕ) := (unitExp (q / chunks q) n).pow (chunks q)

theorem mem_expPoint (q : ℚ) (n : ℕ) : mem (Real.exp q) (expPoint q n) := by
  have hp : 0 < chunks q := Nat.succ_pos _
  have h : |q / chunks q| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (chunks q) : (0 : ℚ) ≤ chunks q), div_le_iff₀ (by positivity), one_mul]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have e := mem_pow (mem_unitExp _ n h) (chunks q)
  rw [← Real.exp_nat_mul, Rat.cast_div, Rat.cast_natCast,
    mul_div_cancel₀ _ (by positivity : (chunks q : ℝ) ≠ 0)] at e
  exact e

def exp (I : QInterval) (n : ℕ) := hull (expPoint I.lo n) (expPoint I.hi n)

theorem mem_exp {x : ℝ} {I : QInterval} (hx : mem x I) (n : ℕ) :
    mem (Real.exp x) (I.exp n) :=
  mem_between (mem_hull_left (mem_expPoint _ _) _) (mem_hull_right _ (mem_expPoint _ _))
    (Real.exp_le_exp.mpr hx.1) (Real.exp_le_exp.mpr hx.2)

end FormalChemResearch.Common.QInterval
