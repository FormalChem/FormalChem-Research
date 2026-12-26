module

public import FormalChemResearch.Morse8GlobalMin.Full.Assembly

@[expose] public section


/-! Three supporting lines in squared distance, for coefficients of
a signed Gram cut. The repulsive endpoint uses convexity of exp, the
attractive part uses monotonicity and a checked rational subdivision. -/

namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition

def strongMax : ℚ := 401/250

theorem short_strong {r : ℝ} (h : morsePair 3 r < -(3/10)) : r < (strongMax:ℝ) := by
  have hv : -(3/10) ≤ (pairRange 10 strongMax strongMax).1 := by decide +kernel
  have hb := ((Rat.cast_le (K := ℝ)).mpr hv).trans (pairRange_sound 10 strongMax strongMax
    (by decide +kernel) (by decide +kernel) _ ⟨le_rfl,le_rfl⟩).1
  push_cast at hb
  by_contra! hn
  have hm : 1 ≤ (strongMax:ℝ) := by norm_num [strongMax]
  exact (not_lt_of_ge (hb.trans ((morsePair_strictMonoOn (by norm_num : (0:ℝ)<3)).monotoneOn
    hm (hm.trans hn) hn))) h

noncomputable def curveCheck (a : ℚ) : List ℕ → Bool
  | [] => decide (strongMax ≤ a)
  | n::ns =>
    let b : ℚ := n/10000
    decide (1 ≤ a ∧ a ≤ b ∧ |3*(1-a)| ≤ 8 ∧
      -2991/2000 ≤ (pairRange 8 a a).1 - 23/50*b^2) && curveCheck b ns

theorem curve_sound (a : ℚ) (ns : List ℕ) (h : curveCheck a ns = true)
    {r : ℝ} (hl : (a:ℝ) ≤ r) (hu : r ≤ (strongMax:ℝ)) :
    -2991/2000 ≤ morsePair 3 r - 23/50*r^2 := by
  induction ns generalizing a with
  | nil =>
    have ha : (strongMax:ℝ) ≤ a := by exact_mod_cast of_decide_eq_true h
    have ht : r = (strongMax:ℝ) := le_antisymm hu (ha.trans hl)
    rw [ht]
    have hq : -2991/2000 ≤ (pairRange 8 strongMax strongMax).1 - 23/50*strongMax^2 :=
      by decide +kernel
    have hv := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hv
    exact hv.trans (sub_le_sub (pairRange_sound 8 strongMax strongMax
      (by decide +kernel) (by decide +kernel) _ ⟨le_rfl,le_rfl⟩).1 le_rfl)
  | cons n ns ih =>
    obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₁,_,he,hv⟩ := of_decide_eq_true hc
    rcases le_total r (((n:ℚ)/10000):ℝ) with hs|hs
    · have hp : 1 ≤ (a:ℝ) := by exact_mod_cast h₁
      have hm := (morsePair_strictMonoOn (by norm_num : (0:ℝ)<3)).monotoneOn hp (hp.trans hl) hl
      have hb := (pairRange_sound 8 a a he he _ ⟨le_rfl,le_rfl⟩).1.trans hm
      have hq := (Rat.cast_le (K := ℝ)).mpr hv
      have ht := pow_le_pow_left₀ (by linarith only [hl,hp] : 0 ≤ r) hs 2
      push_cast at hq ht
      linarith only [ht,hb,hq]
    · exact ih _ hr (by push_cast; exact hs)

theorem strong_curve {r : ℝ} (hp : 0 ≤ r) (hw : morsePair 3 r < -(3/10)) :
    -2991/2000 ≤ morsePair 3 r - 23/50*r^2 := by
  rcases le_total r 1 with h|h
  · nlinarith only [morsePair_ge_neg_one 3 r,pow_le_pow_left₀ hp h 2]
  · exact curve_sound 1 [10378,10498,10578,10640,10693,10741,10786,10830,10875,10922,
      10973,11029,11092,11166,11254,11361,11495,11666,11889,12182,12564,13050,
      13632,14264,14864,15355,15704,15926,16040] (by decide +kernel) (by simpa) (short_strong hw).le

theorem positive_curve (r : ℝ) :
    -563/1000 ≤ morsePair 3 r + 23/50*r^2 := by
  rcases le_total 1 r with h|h
  · nlinarith only [morsePair_ge_neg_one 3 r,pow_le_pow_left₀ zero_le_one h 2]
  · have hm : 3*(1-r) ≤ morseU 3 r-1 := by
      unfold morseU
      linarith only [Real.add_one_le_exp (3*(1-r))]
    unfold morsePair
    nlinarith only [pow_le_pow_left₀ (by linarith only [h]) hm 2,sq_nonneg (473*r-450)]

theorem weak_curve {r : ℝ} (hr : 3987/5000 ≤ r) (hw : -(3/10) ≤ morsePair 3 r) :
    883/1000 ≤ morsePair 3 r + 23/50*r^2 := by
  have hs := long_weak r hr hw
  norm_num [weakRadius] at hs
  nlinarith only [hw,pow_le_pow_left₀ (by norm_num) hs 2]

end Morse8
