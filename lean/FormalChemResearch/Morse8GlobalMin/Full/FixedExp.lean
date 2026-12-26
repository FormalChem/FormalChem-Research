module

public import FormalChemResearch.Morse8GlobalMin.Full.Fixed

@[expose] public section


/-! A common integer denominator for the degree eight Taylor enclosure.
The argument is divided by 32 before exponentiation. -/

namespace Morse8
open MorseSeparationAndTransition
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def expDen : ℤ := 32*unitZ
def expNorm : ℤ := 362880*expDen^9

def expPoly (x : ℤ) : ℤ :=
  expNorm + 362880*expDen^8*x + 181440*expDen^7*x^2 + 60480*expDen^6*x^3 +
    15120*expDen^5*x^4 + 3024*expDen^4*x^5 + 504*expDen^3*x^6 +
    72*expDen^2*x^7 + 9*expDen*x^8

def expDown (x : ℤ) := max 0 (expPoly x - 2*|x|^9)
def expUp (x : ℤ) := expPoly x + 2*|x|^9
def lowerExp (x : ℤ) := (expDown x)^32 * unitZ / expNorm^32
def upperExp (x : ℤ) := (expUp x)^32 * unitZ / expNorm^32 + 1

private theorem poly_eq (x : ℤ) :
    (expPoly x:ℝ) / expNorm =
      ∑ m ∈ Finset.range 9, ((x:ℝ)/expDen)^m / (m.factorial:ℝ) := by
  have hd : (0:ℝ) < expDen := by norm_num [expDen,unitZ]
  norm_num [expPoly,expNorm,Finset.sum_range_succ,Nat.factorial]
  field_simp
  ring

private theorem exp_step (x : ℤ) (hx : |x| ≤ expDen) :
    (expDown x:ℝ)/expNorm ≤ Real.exp ((x:ℝ)/expDen) ∧
      Real.exp ((x:ℝ)/expDen) ≤ (expUp x:ℝ)/expNorm := by
  have hd : (0:ℝ) < expDen := by norm_num [expDen,unitZ]
  have hn : (0:ℝ) < expNorm := by unfold expNorm; push_cast; positivity
  have hy : |(x:ℝ)/expDen| ≤ 1 := by
    rw [abs_div,abs_of_pos hd,div_le_one hd]
    exact_mod_cast hx
  have hu := Real.exp_bound hy (by decide : 0 < 9)
  rw [← poly_eq,abs_div,abs_of_pos hd] at hu
  norm_num [Nat.factorial] at hu
  have he : (|(x:ℝ)| / expDen)^9 * ((10:ℝ)/(362880*9)) ≤
      (2*|(x:ℝ)|^9)/expNorm := by
    unfold expNorm
    push_cast
    field_simp
    nlinarith only [show 0 ≤ |(x:ℝ)|^9 by positivity]
  have hb : |Real.exp ((x:ℝ)/expDen) - (expPoly x:ℝ) / expNorm| ≤
      2*|(x:ℝ)|^9 / expNorm := by
    refine hu.trans ?_
    convert he using 1; ring
  rw [abs_le] at hb
  unfold expDown expUp
  push_cast
  rw [← max_div_div_right hn.le,zero_div,sub_div,add_div]
  exact ⟨max_le (Real.exp_pos _).le (by linarith only [hb]),by linarith only [hb]⟩

theorem fixed_exp (x : ℤ) (hx : |x| ≤ expDen) :
    fp (lowerExp x) ≤ Real.exp (fp x) ∧ Real.exp (fp x) ≤ fp (upperExp x) := by
  have hu : (0:ℝ) < unitZ := by norm_num [unitZ]
  have hn : (0:ℤ) < expNorm^32 := by decide
  have he : Real.exp (fp x) = Real.exp ((x:ℝ)/expDen)^32 := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [fp,expDen,Int.cast_mul,Int.cast_ofNat,Nat.cast_ofNat]
    ring
  have hc (n : ℤ) : ((n^32*unitZ:ℤ):ℝ)/((expNorm^32:ℤ):ℝ)/unitZ =
      ((n:ℝ)/expNorm)^32 := by
    rw [div_right_comm,Int.cast_mul,mul_div_cancel_right₀ _ hu.ne',div_pow]
    push_cast
    rfl
  obtain ⟨hl,hh⟩ := exp_step x hx
  have hp : 0 ≤ (expDown x:ℝ)/expNorm :=
    div_nonneg (by exact_mod_cast (show 0 ≤ expDown x from le_max_left _ _))
      (by exact_mod_cast (by decide : (0:ℤ) ≤ expNorm))
  rw [he]
  unfold lowerExp upperExp fp
  refine ⟨(div_le_div_of_nonneg_right (fixed_div_bounds _ _ hn).1 hu.le).trans ?_,
    le_trans ?_ (div_le_div_of_nonneg_right (fixed_div_bounds _ _ hn).2 hu.le)⟩
  · rw [hc]
    exact pow_le_pow_left₀ hp hl _
  · rw [hc]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hh _

def argument (x : ℤ) := 3*(unitZ-x)
def Fixed.u (r : Fixed) : Fixed := ⟨lowerExp (argument r.hi),upperExp (argument r.lo)⟩
def Fixed.good (r : Fixed) := decide (|argument r.lo| ≤ expDen ∧ |argument r.hi| ≤ expDen)

theorem Fixed.has.u {r : Fixed} {x : ℝ} (h : r.has x) (hr : r.good = true) :
    r.u.has (morseU 3 x) := by
  have eq (z : ℤ) : fp (argument z) = 3*(1-fp z) := by
    norm_num [fp,argument,unitZ]
    ring
  obtain ⟨hl,hh⟩ := of_decide_eq_true hr
  refine ⟨(fixed_exp _ hh).1.trans (Real.exp_le_exp.mpr ?_),
    le_trans (Real.exp_le_exp.mpr ?_) (fixed_exp _ hl).2⟩
  · rw [eq]; linarith only [h.2]
  · rw [eq]; linarith only [h.1]

end Morse8
