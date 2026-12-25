module

public import FormalChemResearch.Morse8GlobalMin.Full.KernelMorse

@[expose] public section


/-! Rational enclosures for the physical Morse pair, with outward dyadic rounding. -/

namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition

def target : ℚ := -2204290079 / 100000000

noncomputable def series (y : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => series y n + y^n / (n.factorial : ℚ)

private theorem cast_series (y : ℚ) (n : ℕ) :
    (series y n : ℝ) = ∑ i ∈ Finset.range n, (y : ℝ)^i / (i.factorial : ℝ) := by
  induction n with
  | zero => simp [series]
  | succ n ih => simp [series, Finset.sum_range_succ, ih]

noncomputable def positiveExp (n : ℕ) (y : ℚ) : ℚ × ℚ :=
  let s := series y (n+1)
  (s^16, (s + 2 * y^(n+1) / (n+1).factorial)^16)

private theorem positiveExp_sound (n : ℕ) (y : ℚ) (h : 0 ≤ y) (h' : y ≤ 1/2) :
    0 < ((positiveExp n y).1 : ℝ) ∧
    ((positiveExp n y).1 : ℝ) ≤ Real.exp (16 * y) ∧
    Real.exp (16 * y) ≤ ((positiveExp n y).2 : ℝ) := by
  have hy : 0 ≤ (y : ℝ) := by exact_mod_cast h
  have hl := exp_taylor_lower_bound hy n
  have hu := exp_taylor_upper_bound hy (by simpa using (Rat.cast_le (K := ℝ)).mpr h') n
  have hp : 0 < ∑ i ∈ Finset.range (n+1), (y : ℝ)^i / (i.factorial : ℝ) :=
    Finset.sum_pos' (fun i _ => by positivity) ⟨0, by simp, by simp⟩
  rw [show (16 : ℝ) = (16 : ℕ) by norm_num, Real.exp_nat_mul]
  unfold positiveExp
  push_cast [cast_series]
  exact ⟨pow_pos hp _, pow_le_pow_left₀ hp.le (sub_nonneg.mp hl) _,
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [hu]) _⟩

noncomputable def expRange (n : ℕ) (x : ℚ) : ℚ × ℚ :=
  if x < 0 then
    let b := positiveExp n (-x/16)
    (b.2⁻¹, b.1⁻¹)
  else positiveExp n (x/16)

theorem expRange_sound (n : ℕ) (x : ℚ) (hx : |x| ≤ 8) :
    ((expRange n x).1 : ℝ) ≤ Real.exp x ∧ Real.exp x ≤ ((expRange n x).2 : ℝ) := by
  rw [abs_le] at hx
  unfold expRange
  split
  · obtain ⟨hp,hl,hu⟩ := positiveExp_sound n (-x/16) (by linarith) (by linarith)
    rw [show 16 * ((-x/16 : ℚ) : ℝ) = -x by push_cast; ring, Real.exp_neg] at hl hu
    push_cast
    constructor
    · simpa using one_div_le_one_div_of_le (by positivity) hu
    · simpa using one_div_le_one_div_of_le hp hl
  · obtain ⟨_,hl,hu⟩ := positiveExp_sound n (x/16) (by linarith) (by linarith)
    rw [show 16 * ((x/16 : ℚ) : ℝ) = x by push_cast; ring] at hl hu
    exact ⟨hl,hu⟩

noncomputable def pairRange (n : ℕ) (a b : ℚ) : ℚ × ℚ :=
  let l := (expRange n (3*(1-b))).1
  let h := (expRange n (3*(1-a))).2
  ((max 0 (max (l-1) (1-h)))^2 - 1, (max (h-1) (1-l))^2 - 1)

theorem pairRange_sound (n : ℕ) (a b : ℚ) (ha : |3*(1-a)| ≤ 8) (hb : |3*(1-b)| ≤ 8)
    (r : ℝ) (hr : a ≤ r ∧ r ≤ b) :
    ((pairRange n a b).1 : ℝ) ≤ morsePair 3 r ∧
    morsePair 3 r ≤ ((pairRange n a b).2 : ℝ) := by
  let l : ℝ := (expRange n (3*(1-b))).1
  let h : ℝ := (expRange n (3*(1-a))).2
  let u := morseU 3 r
  have hl : l ≤ u := (expRange_sound n _ hb).1.trans
    (Real.exp_le_exp.mpr (by push_cast; linarith))
  have hu : u ≤ h := (Real.exp_le_exp.mpr (by push_cast; linarith)).trans
    (expRange_sound n _ ha).2
  have h₁ : max 0 (max (l-1) (1-h)) ≤ |u-1| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact (sub_le_sub_right hl _).trans (le_abs_self _)
    · linarith only [hu, neg_le_abs (u-1)]
  have h₂ : |u-1| ≤ max (h-1) (1-l) := by
    rw [abs_le]
    constructor
    · linarith only [hl, le_max_right (h-1) (1-l)]
    · exact (sub_le_sub_right hu _).trans (le_max_left _ _)
  have lo := pow_le_pow_left₀ (le_max_left _ _) h₁ 2
  have hi := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at lo hi
  unfold pairRange
  push_cast
  exact ⟨sub_le_sub_right lo 1, sub_le_sub_right hi 1⟩

def dyadic (bits : ℕ) (b : ℚ × ℚ) : ℤ × ℤ :=
  (⌊b.1 * 2^bits⌋, ⌈b.2 * 2^bits⌉)

theorem dyadic_sound (bits : ℕ) (b : ℚ × ℚ) (x : ℝ) (h : b.1 ≤ x ∧ x ≤ b.2) :
    ((dyadic bits b).1 : ℝ) / 2^bits ≤ x ∧ x ≤ ((dyadic bits b).2 : ℝ) / 2^bits := by
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.1 (by positivity))
    simpa [dyadic] using (Rat.cast_le (K := ℝ)).mpr (Int.floor_le (b.1 * 2^bits))
  · apply (le_div_iff₀ (by positivity)).2
    refine (mul_le_mul_of_nonneg_right h.2 (by positivity)).trans ?_
    simpa [dyadic] using (Rat.cast_le (K := ℝ)).mpr (Int.le_ceil (b.2 * 2^bits))

theorem pair_formula (r : ℝ) :
    morsePair 3 r = Real.exp (-6*(r-1)) - 2 * Real.exp (-3*(r-1)) := by
  rw [show -6*(r-1) = 3*(1-r) + 3*(1-r) by ring, Real.exp_add,
    show -3*(r-1) = 3*(1-r) by ring]
  unfold morsePair morseU
  ring

end Morse8
