module

public import FormalChemResearch.Morse8GlobalMin.Full.GramCurve

@[expose] public section


namespace Morse8
open MorseSeparationAndTransition
set_option maxHeartbeats 1500000

def gramDen : ℤ := 100000000000000

abbrev Knot := ℤ × ℤ
def segment (c : ℤ) : Knot × Knot :=
  if c ≤ -19*gramDen then ((-20,-152150),(-19,-147600))
  else if c ≤ -14*gramDen then ((-19,-147600),(-14,-135250))
  else if c ≤ -8*gramDen then ((-14,-135250),(-8,-121040))
  else if c ≤ 0 then ((-8,-121040),(0,-102860))
  else if c ≤ 8*gramDen then ((0,-102860),(8,-85380))
  else if c ≤ 16*gramDen then ((8,-85380),(16,-68450))
  else if c ≤ 24*gramDen then ((16,-68450),(24,-51990))
  else ((24,-51990),(32,-35950))

def fit (c : ℤ) (a b : Knot) : ℤ :=
  (a.2*(b.1*gramDen-c) + b.2*(c-a.1*gramDen))/(b.1-a.1)

def goodSegment (c : ℤ) (a b : Knot) :=
  decide (a ∈ knots ∧ b ∈ knots ∧ a.1 < b.1 ∧ a.1*gramDen ≤ c ∧ c ≤ b.1*gramDen)

def scoreZ (c : ℤ) (w : Bool) :=
  if w then -23430*gramDen+6431*c else fit c (segment c).1 (segment c).2

def scoreOK (c : ℤ) (w : Bool) :=
  if w then decide (0 ≤ c) else goodSegment c (segment c).1 (segment c).2

private theorem interpolate {c : ℤ} {a b : Knot} (h : goodSegment c a b = true)
    {r : ℝ} (hc : gramBox.covered gramCheck) (hl : 3987/5000 ≤ r) (hu : r ≤ (strongMax:ℝ)) :
    (fit c a b:ℝ) ≤ 100000*(gramDen:ℝ)*tilted (3/10) r + 2500*((c:ℝ)*r^2) := by
  obtain ⟨ha,hb,hd,ha',hb'⟩ := of_decide_eq_true h
  have h₁ := knot_curve hc hl hu a ha
  have h₂ := knot_curve hc hl hu b hb
  have hw : (0:ℝ) ≤ b.1*(gramDen:ℝ)-c := sub_nonneg.mpr (by exact_mod_cast hb')
  have hz : (0:ℝ) ≤ (c:ℝ)-a.1*(gramDen:ℝ) := sub_nonneg.mpr (by exact_mod_cast ha')
  have hv : fit c a b*(b.1-a.1) ≤ a.2*(b.1*gramDen-c) + b.2*(c-a.1*gramDen) :=
    Int.ediv_mul_le _ (sub_pos.mpr hd).ne'
  have hv' := (Int.cast_le (R := ℝ)).mpr hv
  push_cast at hv'
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (show (a.1:ℝ) < b.1 by exact_mod_cast hd))
  linarith only [hv',mul_le_mul_of_nonneg_right h₁ hw,mul_le_mul_of_nonneg_right h₂ hz]

theorem gram_score {c : ℤ} {w : Bool} (ok : scoreOK c w = true)
    {r : ℝ} (hc : gramBox.covered gramCheck) (hr : 3987/5000 ≤ r)
    (hw : w = true ↔ -(3/10) ≤ morsePair 3 r) :
    (scoreZ c w:ℝ) ≤ 100000*(gramDen:ℝ)*tilted (3/10) r + 2500*((c:ℝ)*r^2) := by
  cases w
  · exact interpolate ok hc hr (short_strong (lt_of_not_ge (fun h => by cases hw.mpr h))).le
  · have hp : (0:ℝ) ≤ c := by exact_mod_cast (of_decide_eq_true ok : 0 ≤ c)
    have hd := long_weak r hr (hw.mp rfl)
    have hh := weak_tilt_floor hd
    have hl : 6431 ≤ 2500*r^2 := by
      norm_num [weakRadius] at hd
      linarith only [pow_le_pow_left₀ (by norm_num) hd 2]
    simp only [scoreZ,ite_true,gramDen]
    push_cast
    linarith only [hh,mul_le_mul_of_nonneg_left hl hp]

end Morse8
